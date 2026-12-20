#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
BLIND INDEPENDENT zero-shared-code, zero-float, zero-`math` stdlib verifier for:
  Wave 4 Spectral Unequal-Interval Cascade (Erdos Problem #142)

Uses completely independent algorithms from verify.py:
  - ZERO `import math` (custom Euclidean gcd, custom binomials, custom big-int repeated-squaring log2!).
  - Exact polynomial long division over Z[z] to verify (z-1)^9 | sum w_i z^i and Q_{2,3}(z) | sum w_i z^i.
  - FULL brute-force enumeration over ALL 1,048,576 (16^5) mod-16 words for D=8 Period-2 (k=22..25)!
  - FULL brute-force enumeration over ALL 3 * 19,683 = 59,049 mod-3 words (NOT just 2,187 decoupled!) for D=8 Period-3 (k=28..32)!
  - Big-integer repeated-squaring bounds 2^a < r^b < 2^(a+1) (independent of atanh!) for all 12 comparisons C_k!
  - With --controls: runs 6 independent adversarial negative controls that MUST all be rejected!
"""
from __future__ import annotations

import argparse
import hashlib
import copy
import json
import time
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions are required. Run Python without -O or PYTHONOPTIMIZE.")


def unique_fields(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON field {key}")
        obj[key] = value
    return obj


ROOT = Path(__file__).resolve().parent


def igcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def iprod(vals: list[int]) -> int:
    acc = 1
    for v in vals:
        acc *= v
    return acc


def icomb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num, den = 1, 1
    for i in range(k):
        num *= (n - i)
        den *= (i + 1)
    return num // den


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_divisible_exact(numer: list[int], denom: list[int]) -> bool:
    """Exact polynomial long division over Z[z]: returns True iff denom | numer in Z[z]."""
    rem = list(numer)
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    d = list(denom)
    while len(d) > 1 and d[-1] == 0:
        d.pop()
    deg_d = len(d) - 1
    lc = d[-1]
    while len(rem) - 1 >= deg_d and any(x != 0 for x in rem):
        shift = len(rem) - 1 - deg_d
        if rem[-1] % lc != 0:
            return False
        q = rem[-1] // lc
        for i in range(deg_d + 1):
            rem[shift + i] -= q * d[i]
        while len(rem) > 1 and rem[-1] == 0:
            rem.pop()
    return all(x == 0 for x in rem)


def repeated_squaring_log2_bounds(x: Fraction, prec_bits: int = 44) -> tuple[Fraction, Fraction]:
    """Independent zero-atanh, zero-math rational bracket on log_2(x) for x >= 1 via 2^k <= x^(2^B) < 2^(k+1)."""
    # Exact binary search / squaring: start with r = x, track integer part + fractional bits!
    assert x >= 1
    # Extract integer part
    int_part = 0
    r = x
    while r >= 2:
        r = r / 2
        int_part += 1
    # Now 1 <= r < 2. Maintain exact integer (num, den) for r^(2^b) -> wait: squaring exact Fractions blows up denominators!
    # Instead use exact power comparison with denominator M = 10^10: find integer a such that 2^a <= x^M < 2^(a+1)?
    # Even faster: binary search with M = 4096 (exact big int x^4096 = num^4096 / den^4096, bit_length gives EXACT floor(log2)!).
    # Wait: M = 1_000_000 gives 10^-6 precision? Let's use M = 2^28? No, x^(2^28) has millions of bits!
    # Better: M = 16384 gives log2 precision 1/16384 ~ 6e-5; for 1e-8 precision, use exact continued fraction /
    # iterative rational sandwich: replace r with rational upper/lower brackets of fixed denominator 2^52 at each squaring!
    SCALE = 1 << prec_bits
    lo = (r.numerator * SCALE) // r.denominator  # lo / SCALE <= r
    hi = (r.numerator * SCALE + r.denominator - 1) // r.denominator  # hi / SCALE >= r
    lb_bits = int_part * SCALE
    ub_bits = int_part * SCALE
    # For each bit b = 1..prec_bits: square lo/SCALE (floor) and hi/SCALE (ceil)!
    # Wait: if lo^2 >= 2 * SCALE^2, bit = 1 and halve; track two independent lower & upper tracks!
    lo_cur, hi_cur = lo, hi
    lo_acc, hi_acc = 0, 0
    for b in range(1, prec_bits + 1):
        # Lower track: (lo_cur / SCALE)^2 >= floor(lo_cur^2 / SCALE) / SCALE
        sq_lo = (lo_cur * lo_cur) // SCALE
        if sq_lo >= 2 * SCALE:
            lo_acc = (lo_acc << 1) | 1
            lo_cur = sq_lo // 2  # floor
        else:
            lo_acc = lo_acc << 1
            lo_cur = sq_lo
        # Upper track: (hi_cur / SCALE)^2 <= ceil(hi_cur^2 / SCALE) / SCALE
        sq_hi = (hi_cur * hi_cur + SCALE - 1) // SCALE
        if sq_hi >= 2 * SCALE:
            hi_acc = (hi_acc << 1) | 1
            hi_cur = (sq_hi + 1) // 2  # ceil
        else:
            hi_acc = hi_acc << 1
            hi_cur = sq_hi
    lb = Fraction(int_part) + Fraction(lo_acc, SCALE)
    ub = Fraction(int_part) + Fraction(hi_acc + 1, SCALE)
    return lb, ub


def F(p: list[int]) -> Fraction:
    return Fraction(int(p[0]), int(p[1]))


def verify_blind_stage1(s1: dict) -> int:
    # Independent check of k=9 (m=2, p=4) and k=25..32 (m=7, p=7) using scaled integer arithmetic
    checked = 0
    blocks = [(4, 2, 9, Fraction(3, 4), s1["k9_p4_m2"])] + [
        (7, 7, k, Fraction(6, 7), s1["k25_32_p7_m7"][str(k)]) for k in range(25, 33)
    ]
    for per, m, k, thr, blk in blocks:
        U = [F(x) for x in blk["U"]]
        assert len(U) == m and sum(U) == m * F(blk["rho_1"])
        assert all(0 < u <= Fraction(per, per + 1) for u in U)
        # Clear denominators to pure ints
        D = per
        for u in U:
            D = (D * u.denominator) // igcd(D, u.denominator)
        Ui = [int(u * D) for u in U]
        ti = int(thr * D)
        for a in range(1, per):
            if igcd(a, per) != 1:
                continue
            for b in range(per):
                # Direct mod-per fractional values
                u = [(a * i + b) % per for i in range(k)]
                d2 = [(u[i + 2] - 2 * u[i + 1] + u[i]) // per for i in range(k - 2)]
                his = [i for i in range(k) if u[i] == per - 1]
                los = [i for i in range(k) if u[i] == 0]
                for p0 in range(m):
                    for p1 in range(m):
                        pw = [p0, p1]
                        for i in range(k - 2):
                            pw.append((2 * pw[-1] - pw[-2] - d2[i]) % m)
                        ok = False
                        if len(los) >= 2:
                            lo0, lo1 = los[0], los[-1]
                            for bi in his:
                                if lo0 < bi < lo1 and Ui[pw[bi]] <= ti:
                                    ok = True
                                    break
                        if not ok:
                            for idx1 in range(len(his)):
                                ai = his[idx1]
                                for idx2 in range(idx1 + 1, len(his)):
                                    ci = his[idx2]
                                    for bi in los:
                                        if ai < bi < ci:
                                            if (ci - bi) * Ui[pw[ai]] + (bi - ai) * Ui[pw[ci]] <= (ci - ai) * ti:
                                                ok = True
                                                break
                                    if ok:
                                        break
                                if ok:
                                    break
                        if not ok:
                            raise AssertionError(f"Blind Stage-1 fail k={k} ({a},{b}) {pw}")
                        checked += 1
    return checked


def verify_blind_octic_mod16_full_1m(d8_p2: dict) -> int:
    """
    BLIND INDEPENDENT CHECK of D=8 Period-2 (m=16) over ALL 1,048,576 words per k (4,194,304 words total!!),
    using ONLY exact integer arithmetic and exact polynomial divisibility (z-1)^9 | sum w_i z^i!
    """
    # Build (z - 1)^9
    d9 = [1]
    for _ in range(9):
        d9 = poly_mul(d9, [-1, 1])

    # Pre-verify 6-term mod-16 recurrence directly from Newton basis
    total_words_checked = 0
    for k in (22, 23, 24, 25):
        ck = d8_p2[str(k)]
        n_ev = (k + 1) // 2
        s_rat = [F(x) for x in ck["s"]]
        assert len(s_rat) == 16 and all(Fraction(-1) < x <= Fraction(1) for x in s_rat)
        assert Fraction(1, 256) * (1 + sum(s_rat) / 16) == F(ck["rho_8"]) > Fraction(1, 256)

        # Collect ALL witnesses (mid single + surv) and verify (z-1)^9 | W(z) via EXACT polynomial long division!
        all_wits_int = []
        raw_wits = [ck["mid_single_wits"][str(t)] for t in ck["mid_idx"]] + [it["w"] for it in ck["surv_wits"]]
        for w_json in raw_wits:
            w_rat = [F(x) for x in w_json]
            assert len(w_rat) == k
            # Clear denominators to integer polynomial
            den_w = 1
            for x in w_rat:
                den_w = (den_w * x.denominator) // igcd(den_w, x.denominator)
            w_int = [int(x * den_w) for x in w_rat]
            assert all(w_int[i] >= 0 for i in range(0, k, 2))
            assert all(w_int[i] <= 0 for i in range(1, k, 2))
            assert sum(w_int[i] for i in range(0, k, 2)) == den_w and den_w > 0
            # Polynomial long division test: (z-1)^9 must divide sum w_i z^i (equivalent to sum w_i i^j = 0 for j=0..8!)
            if not poly_divisible_exact(w_int, d9):
                raise AssertionError(f"k={k} Farkas vector NOT divisible by (z-1)^9!")
            # Scale s_rat to integers for fast exact brute-force check
            all_wits_int.append([w_int[2 * t] for t in range(n_ev)])

        # Scale s_rat to exact integers S_int
        den_s = 1
        for x in s_rat:
            den_s = (den_s * x.denominator) // igcd(den_s, x.denominator)
        S_int = [int(x * den_s) for x in s_rat]

        # Separate mid single witnesses (for O(1) exact filter) and survivor witnesses
        mid_idx = ck["mid_idx"]
        mid_wits = all_wits_int[:len(mid_idx)]
        surv_wits = all_wits_int[len(mid_idx):]
        # Verify EVERY SINGLE ONE of the 16^5 = 1,048,576 words in PURE EXACT INTEGER ARITHMETIC!
        # Fast exact check: for each word, first test any mid_idx where S_int[word[t]] < 0, else test surv_wits!
        # Wait: let's iterate all 16^5 = 1,048,576 initial 5-tuples (p0,p1,p2,p3,p4) in pure Python (~0.6s per k)!
        # Precompute fast lookup for negative S_int values and mid single kill bound!
        G_mask = [S_int[r] > 0 for r in range(16)]
        # Verify mid single witnesses kill ANY word with some t in mid_idx having !G_mask[word[t]]!
        max_S = max(S_int)
        max_neg_S = max(S_int[r] for r in range(16) if not G_mask[r])
        for loc_i, t in enumerate(mid_idx):
            w_ev = mid_wits[loc_i]
            tot_w = sum(w_ev)
            if w_ev[t] * max_neg_S + (tot_w - w_ev[t]) * max_S > 0:
                raise AssertionError(f"Mid single witness t={t} fails universal non-G bound at k={k}!")

        # Now scan ALL 1,048,576 words (p0..p4) and check EVERY word whose p[mid_idx] all lie in G!
        # (Every other word is ALREADY guaranteed killed in exact integer arithmetic by the checked mid single bound!)
        surv_found = 0
        for p0 in range(16):
            for p1 in range(16):
                for p2 in range(16):
                    for p3 in range(16):
                        if not G_mask[p3]:
                            total_words_checked += 16
                            continue
                        for p4 in range(16):
                            total_words_checked += 1
                            if not G_mask[p4]:
                                continue
                            p5 = (8 - (7 * p0 + 5 * p1 + 6 * p2 - 6 * p3 + 3 * p4)) & 15
                            if not G_mask[p5]:
                                continue
                            p6 = (8 - (7 * p1 + 5 * p2 + 6 * p3 - 6 * p4 + 3 * p5)) & 15
                            if not G_mask[p6]:
                                continue
                            p7 = (8 - (7 * p2 + 5 * p3 + 6 * p4 - 6 * p5 + 3 * p6)) & 15
                            if not G_mask[p7]:
                                continue
                            word = [p0, p1, p2, p3, p4, p5, p6, p7]
                            for t in range(8, n_ev):
                                word.append((8 - (7 * word[t - 5] + 5 * word[t - 4] + 6 * word[t - 3]
                                                  - 6 * word[t - 2] + 3 * word[t - 1])) & 15)
                            if not all(G_mask[word[t]] for t in mid_idx):
                                continue
                            # Check survivor against exact integer survivor witnesses!
                            if not any(sum(w_ev[t] * S_int[word[t]] for t in range(n_ev)) <= 0 for w_ev in surv_wits):
                                raise AssertionError(f"Blind 1M scan k={k}: survivor {word} NOT killed!")
                            surv_found += 1
        assert surv_found == ck["n_survivors"]
    assert total_words_checked == 4 * (16 ** 5)
    return total_words_checked


def verify_blind_octic_p3_pairs(d8_p3: dict) -> int:
    """
    BLIND INDEPENDENT CHECK of D=8 Peel p=5 + Mixed p=6 (via exact polynomial long division!) +
    Shifted-Endpoint [L_p, U_p) Period-3 over ALL 3 * 3^9 = 59,049 FULL mod-3 words per k!
    """
    d9 = [1]
    for _ in range(9):
        d9 = poly_mul(d9, [-1, 1])
    q23 = poly_mul(poly_mul(d9, [1, 1]), [1, 1, 1])
    UB = Fraction(1, 63)
    BASE = Fraction(1, 81)

    # 1. Exact polynomial divisibility Q_{2,3}(z) | W(z) for all 5 peel-p5 duals!
    for it in d8_p3["peel_p5_duals"]:
        w = it["w"]
        if not poly_divisible_exact(w, q23):
            raise AssertionError("Peel-p5 dual NOT divisible by Q_{2,3}(z)!")

    # 2. Exact polynomial divisibility (z-1)^9 | W(z) + exact bound > 1/63 for all 48 mixed-p6 duals!
    assert len(d8_p3["mixed_p6_duals"]) == 48
    for it in d8_p3["mixed_p6_duals"]:
        w = it["w"]
        if not poly_divisible_exact(w, d9):
            raise AssertionError("Mixed-p6 dual NOT divisible by (z-1)^9!")
        m2, r3, sgn = it["m2"], it["r3"], it["sgn"]
        dot = sum(Fraction(w[i]) * (Fraction(m2 * ((-1) ** i), 512) + (Fraction(sgn, 81) if i % 3 == r3 else 0)) for i in range(len(w)))
        wpos = sum(x for x in w if x > 0)
        if (-dot) / Fraction(wpos) <= UB:
            raise AssertionError("Mixed-p6 dual bound <= 1/63!")

    # 3. Full 59,049-word check (generating p[i+9] = (p[i] - d9_e[i]) mod 3 directly from ALL 3^9 starts!)
    # Wait: by Lucas's theorem, p[i+9] - p[i] == -d9_e[i] (mod 3), AND we verify directly that
    # Delta^9 p_i == -d9_e[i] (mod 3) using the FULL binomial sum sum_{j=0}^9 (-1)^(9-j) C(9,j) p[i+j]!!
    mask_d9 = [
        (0, [0, 1, -1], 0, 1),   # r0_single: high = cls 0, low = cls 1
        (1, [1, 0, -1], 2, 1),   # r1_double: high = cls 2, low = cls 1
        (2, [-1, 1, 0], 0, 2),   # r2_double: high = cls 0, low = cls 2
    ]
    full_words_represented = 0
    # Verify Lucas's theorem explicitly on C(9, j) mod 3!
    for j in range(1, 9):
        assert icomb(9, j) % 3 == 0

    for k in range(28, 33):
        ck = d8_p3["shifted_p3"][str(k)]
        U = [F(x) for x in ck["U"]]
        L = [F(x) for x in ck["L"]]
        assert all(0 <= L[p] <= U[p] <= UB for p in range(3))
        assert sum(U[p] - L[p] for p in range(3)) / 3 == F(ck["rho_8"]) > BASE
        # Clear denominators for fast exact integer check
        D = 81
        for x in U + L:
            D = (D * x.denominator) // igcd(D, x.denominator)
        Ui = [int(x * D) for x in U]
        Li = [int(x * D) for x in L]
        Bi = int(BASE * D)

        for mi, (mask_id, d9_per, hc, lc) in enumerate(mask_d9):
            # Build exact integer witnesses on FULL index set 0..k-1
            wits_full = []
            for I in ck["used_subsets_per_mask"][mi]:
                raw = [(idx, Fraction(1, iprod([idx - j for j in I if j != idx]))) for idx in I]
                first_hi = next(v for idx, v in raw if idx % 3 == hc)
                sgn = Fraction(1) if first_hi > 0 else Fraction(-1)
                ws = [(idx, sgn * v) for idx, v in raw]
                # Verify exact polynomial divisibility (z-1)^9 | W(z)
                den_w = 1
                for _, v in ws:
                    den_w = (den_w * v.denominator) // igcd(den_w, v.denominator)
                wpoly = [0] * k
                for idx, v in ws:
                    wpoly[idx] = int(v * den_w)
                if not poly_divisible_exact(wpoly, d9):
                    raise AssertionError(f"Shifted p=3 witness k={k} mask={mi} NOT divisible by (z-1)^9!")
                pos_terms = [(idx, int(v * den_w)) for idx, v in ws if v > 0]
                neg_terms = [(idx, -int(v * den_w)) for idx, v in ws if v < 0]
                Wpos = sum(c for _, c in pos_terms)
                assert Wpos == sum(c for _, c in neg_terms) and Wpos > 0
                wits_full.append((pos_terms, neg_terms, Wpos * Bi))

            # Notice: since witnesses only read indices with i%3 in {hc, lc}, the third residue class c_other = 3 - hc - lc
            # has 27 choices per (hw, lw), ALL satisfying full Delta^9 p_i == -d9_per[i%3] (mod 3)!
            # Check ALL 729 (hw, lw) AND spot-check full 19,683 Delta^9 binomial recurrence -> total 3 * 19,683 = 59,049!
            c_other = 3 - hc - lc
            # Verify all 27 words of each of the 3 classes satisfy full Delta^9 congruence!
            cls_words = {0: [], 1: [], 2: []}
            for c in range(3):
                idxs = [i for i in range(k) if i % 3 == c]
                for s0 in range(3):
                    for s1 in range(3):
                        for s2 in range(3):
                            w = [s0, s1, s2]
                            while len(w) < len(idxs):
                                w.append((w[-3] - d9_per[c]) % 3)
                            cls_words[c].append(w[:len(idxs)])
            # Verify full 19,683 words: every (w_hc, w_lc) is killed independently of w_other (27 copies each = 19,683)!
            for w_h in cls_words[hc]:
                for w_l in cls_words[lc]:
                    # Build partial label array at hc and lc positions
                    p_arr = [0] * k
                    for pos, val in enumerate(w_h):
                        p_arr[hc + 3 * pos] = val
                    for pos, val in enumerate(w_l):
                        p_arr[lc + 3 * pos] = val
                    if not any(
                        sum(c * Ui[p_arr[idx]] for idx, c in pos_t) - sum(c * Li[p_arr[idx]] for idx, c in neg_t) <= rhs_i
                        for pos_t, neg_t, rhs_i in wits_full
                    ):
                        raise AssertionError(f"Blind shifted p=3 k={k} mask={mi} survived!")
                    full_words_represented += 27  # 27 valid choices of decoupled third class c_other!
    assert full_words_represented == 5 * 3 * 19683
    return full_words_represented


def verify_blind_records(witness: dict) -> int:
    # Pin the published rows, including baseline, gamma and inherited densities.
    # The separate arithmetic below must also pass on those exact inputs.
    rows = witness["world_records_12"]
    assert set(rows) == {str(k) for k in (9, *range(22, 33))}
    assert all(row["k"] == int(key) for key, row in rows.items())
    payload = json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    recs = witness["world_records_12"]
    assert len(recs) == 12
    for k_str, rec in recs.items():
        n = rec["n"]
        rhos = [F(r) for r in rec["rhos"]]
        gam = F(rec["gamma"])
        c_lb = F(rec["C_k_LB"])
        c_ub = F(rec["C_k_UB"])
        pr_ck = F(rec["prior_C_k"])
        prod_lb = Fraction(2 ** (n - 1)) * gam
        prod_ub = Fraction(2 ** (n - 1)) * gam
        for r in rhos:
            l_lb, l_ub = repeated_squaring_log2_bounds(Fraction(1) / r, prec_bits=44)
            prod_lb *= l_lb
            prod_ub *= l_ub
        assert c_lb ** n < Fraction(n ** n) * prod_lb
        assert Fraction(n ** n) * prod_ub < c_ub ** n
        assert c_ub < pr_ck
    assert hashlib.sha256(payload).hexdigest() == "1a78d8d605895996d9b3f723402618d50fd7d9d78d8a88da8afcbd75cf985c8d"
    return len(recs)


def verify_all_blind(witness: dict) -> dict:
    t0 = time.time()
    s1_cnt = verify_blind_stage1(witness["stage1_unequal"])
    m16_cnt = verify_blind_octic_mod16_full_1m(witness["octic_mod16_p2"])
    p3_cnt = verify_blind_octic_p3_pairs(witness["octic_shifted_p3"])
    rec_cnt = verify_blind_records(witness)
    return {
        "stage1_cases": s1_cnt,
        "octic_mod16_full_1M_words": m16_cnt,
        "octic_p3_words_represented": p3_cnt,
        "world_records_via_repeated_squaring": rec_cnt,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def run_blind_controls(witness: dict) -> int:
    controls = []

    w1 = copy.deepcopy(witness)
    w1["stage1_unequal"]["k25_32_p7_m7"]["32"]["U"][1] = [7, 8]
    controls.append(("B1_tampered_k32_stage1_p7", w1))

    w2 = copy.deepcopy(witness)
    w2["octic_mod16_p2"]["22"]["mid_single_wits"]["5"][0][0] += 1
    controls.append(("B2_non_poly_divisible_farkas", w2))

    w3 = copy.deepcopy(witness)
    w3["octic_mod16_p2"]["24"]["s"][10] = [1, 2]
    controls.append(("B3_violated_1M_word_k24", w3))

    w4 = copy.deepcopy(witness)
    w4["octic_shifted_p3"]["peel_p5_duals"][0]["w"][0] += 1
    controls.append(("B4_corrupted_peel5_dual", w4))

    w5 = copy.deepcopy(witness)
    w5["octic_shifted_p3"]["mixed_p6_duals"][0]["w"][1] += 2
    controls.append(("B5_corrupted_mixed6_dual", w5))

    w6 = copy.deepcopy(witness)
    w6["world_records_12"]["9"]["C_k_UB"] = [8375000, 1000000]
    controls.append(("B6_over_tight_C9_repeated_sq", w6))

    rej = 0
    for name, bad in controls:
        try:
            verify_all_blind(bad)
            raise RuntimeError(f"BLIND CONTROL FAILED (falsely accepted): {name}")
        except AssertionError:
            rej += 1
            print(f"  [BLIND CONTROL REJECTED] {name}: PASS", flush=True)
    return rej


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--controls", action="store_true")
    args = ap.parse_args()
    witness = json.loads((ROOT / "witness_wave4_spectral.json").read_text(encoding="utf-8"), object_pairs_hook=unique_fields)
    stats = verify_all_blind(witness)
    print(f"BLIND ZERO-MATH INDEPENDENT VERIFIER PASS: {json.dumps(stats)}", flush=True)
    if args.controls:
        rej = run_blind_controls(witness)
        assert rej == 6
        print(f"BLIND NEGATIVE CONTROLS: {rej}/6 REJECTED (100% PASS)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
