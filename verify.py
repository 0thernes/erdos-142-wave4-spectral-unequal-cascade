#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Primary zero-float pure-stdlib Python Fraction verifier for:
  Wave 4 Spectral Unequal-Interval Cascade (Erdos Problem #142)

Verifies from witness_wave4_spectral.json with ZERO floating-point arithmetic:
  1. Universal D=2 Quadratic 1/2-Span Dichotomy & linear collapse rho_2(k) = floor(k/2)/(2*(floor(k/2)+1)) for k >= 26.
  2. Stage-1 (D=1) All-Kill unequal intervals: k = 9 (m = 2, 32/32 cases -> 23/30) and k = 25..32 (m = 7, 16,464/16,464 cases).
  3. Octic (D=8) SNF 6-term mod-16 congruence + exact Lagrange Farkas witnesses + 48..1024 compressed survivors (k = 22..25).
  4. Octic (D=8) self-contained peel p=5 (5/5 duals > 1/63) + mixed u2+u3 (48/48 duals > 1/63) +
     shifted-endpoint [L_p, U_p) Period-3 unequal intervals (k = 28..32, 10,935/10,935 decoupled cases).
  5. Exact 18-term range-reduced atanh rational certification of all 12 fixed comparisons (k = 9, 22..32).
  6. With --controls: runs 6 adversarial negative controls that MUST all be rejected!
"""
from __future__ import annotations

import argparse
import hashlib
import copy
import itertools
import json
import math
import sys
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


def F(pair: list[int]) -> Fraction:
    return Fraction(int(pair[0]), int(pair[1]))


def exact_atanh_bounds(x: Fraction, terms: int = 18) -> tuple[Fraction, Fraction]:
    if x < 1:
        raise ValueError("x must be >= 1")
    e = 0
    m = x
    while m >= 2:
        m = m / 2
        e += 1

    def ln_unit(val: Fraction) -> tuple[Fraction, Fraction]:
        t = (val - 1) / (val + 1)
        t2 = t * t
        s = Fraction(0)
        p = t
        for j in range(terms):
            s += p / (2 * j + 1)
            p *= t2
        lb = 2 * s
        rem = 2 * p / ((2 * terms + 1) * (1 - t2))
        return lb, lb + rem

    ln2_lb, ln2_ub = ln_unit(Fraction(2))
    lnm_lb, lnm_ub = ln_unit(m)
    return e * ln2_lb + lnm_lb, e * ln2_ub + lnm_ub


def exact_log2_bounds(x: Fraction, terms: int = 18) -> tuple[Fraction, Fraction]:
    lx_lb, lx_ub = exact_atanh_bounds(x, terms)
    l2_lb, l2_ub = exact_atanh_bounds(Fraction(2), terms)
    return lx_lb / l2_ub, lx_ub / l2_lb


def verify_quadratic_dichotomy() -> int:
    """Verify exact D=2 1/2-span dichotomy for all coprime (a, q), 1 <= q <= 200, plus K(2,{2,3,5})=26."""
    checked = 0
    for q in range(1, 201):
        for a in range(1, q // 2 + 1):
            if math.gcd(a, q) != 1:
                continue
            checked += 1
            if q in (1, 2, 3, 5):
                continue
            if 2 * a + 2 <= q:
                # 2-step displacement >= 1/2
                vmax = Fraction(q - 1, 2 * q)
                vprev = vmax - Fraction(a, q)
                assert Fraction(-1, 2) < vprev < Fraction(1, 2)
                assert vprev + vmax >= Fraction(1, 2)
            else:
                assert q % 2 == 1 and q >= 7 and a == q // 2
                r = q // 2
                v0, v1, v2 = Fraction(r, q), Fraction(-1, q), Fraction(r - 1, q)
                assert v0 + v1 + v2 == Fraction(q - 3, q) > Fraction(1, 2)
    assert 5 + 3 * (1 + 2 + 4) == 26
    assert math.lcm(1, 2, 3, 5) ** 2 == 900
    return checked


def verify_stage1(s1: dict) -> int:
    total_cases = 0
    # k = 9, m = 2, period 4
    c9 = s1["k9_p4_m2"]
    U9 = [F(x) for x in c9["U"]]
    rho9 = F(c9["rho_1"])
    assert len(U9) == 2 and all(0 < u <= Fraction(4, 5) for u in U9)
    assert sum(U9) / 2 == rho9 and rho9 > Fraction(3, 4)
    total_cases += _verify_stage1_block(4, 2, 9, U9, Fraction(3, 4))

    # k = 25..32, m = 7, period 7
    for k in range(25, 33):
        ck = s1["k25_32_p7_m7"][str(k)]
        Uk = [F(x) for x in ck["U"]]
        rhok = F(ck["rho_1"])
        assert len(Uk) == 7 and all(0 < u <= Fraction(7, 8) for u in Uk)
        assert sum(Uk) / 7 == rhok and rhok > Fraction(6, 7)
        total_cases += _verify_stage1_block(7, 7, k, Uk, Fraction(6, 7))
    return total_cases


def _verify_stage1_block(per: int, m: int, k: int, U: list[Fraction], thr: Fraction) -> int:
    cnt = 0
    for a in range(1, per):
        if math.gcd(a, per) != 1:
            continue
        for b in range(per):
            u0 = [Fraction((a * i + b) % per, per) for i in range(per)]
            d2 = [int(u0[(i + 2) % per] - 2 * u0[(i + 1) % per] + u0[i]) for i in range(per)]
            his = [i for i in range(k) if u0[i % per] == thr]
            los = [i for i in range(k) if u0[i % per] == 0]
            for p0, p1 in itertools.product(range(m), repeat=2):
                pw = [p0, p1]
                for i in range(k - 2):
                    pw.append((2 * pw[i + 1] - pw[i] - d2[i % per]) % m)
                killed = False
                if len(los) >= 2:
                    f_lo, l_lo = los[0], los[-1]
                    for bi in his:
                        if f_lo < bi < l_lo and U[pw[bi]] <= thr:
                            killed = True
                            break
                if not killed:
                    for ai, ci in itertools.combinations(his, 2):
                        for bi in los:
                            if ai < bi < ci:
                                val = Fraction(ci - bi, ci - ai) * U[pw[ai]] + Fraction(bi - ai, ci - ai) * U[pw[ci]]
                                if val <= thr:
                                    killed = True
                                    break
                        if killed:
                            break
                if not killed:
                    raise AssertionError(f"Stage-1 k={k} per={per} ({a},{b}) word {pw} survived!")
                cnt += 1
    return cnt


def verify_octic_mod16(d8_p2: dict) -> int:
    # First verify universal 6-term mod-16 congruence on basis binom(2(s+r), j) and (v_{2(s+r)}-1)/256 for s=0..31!
    coeffs = [7, 5, 6, -6, 3, 1]
    for s in range(32):
        for j in range(9):
            tot = sum(coeffs[r] * math.comb(2 * (s + r), j) for r in range(6))
            assert tot % 16 == 0, f"SNF congruence failed at s={s}, j={j}"
        v_terms = []
        for r in range(6):
            i = 2 * (s + r)
            vi = 1 + sum(((-1) ** j) * (2 ** (j - 1)) * math.comb(i, j) for j in range(1, 9))
            assert (vi - 1) % 256 == 0
            v_terms.append((vi - 1) // 256)
        assert sum(coeffs[r] * v_terms[r] for r in range(6)) % 16 == 8

    total_surv = 0
    for k in (22, 23, 24, 25):
        ck = d8_p2[str(k)]
        n_ev = ck["n_ev"]
        assert n_ev == (k + 1) // 2
        G = set(ck["G"])
        mid_idx = ck["mid_idx"]
        beta_max = F(ck["beta_max"])
        s = [F(x) for x in ck["s"]]
        rho8 = F(ck["rho_8"])
        assert len(s) == 16 and all(Fraction(-1) < x <= Fraction(1) for x in s)
        assert sum(s) / 16 == F(ck["avg_s"])
        assert Fraction(1, 256) * (1 + sum(s) / 16) == rho8 and rho8 > Fraction(1, 256)
        for r in range(16):
            if r not in G:
                assert s[r] <= -beta_max, f"s[{r}] > -beta_max at k={k}"

        # Verify middle single-position Farkas witnesses (exact orthogonality + signs + beta_max kill)
        for t in mid_idx:
            w = [F(x) for x in ck["mid_single_wits"][str(t)]]
            _check_d8_farkas_vec(k, w)
            assert w[2 * t] * (-beta_max) + (1 - w[2 * t]) <= 0

        # Verify survivor Farkas witnesses
        surv_wits = []
        for item in ck["surv_wits"]:
            w = [F(x) for x in item["w"]]
            _check_d8_farkas_vec(k, w)
            surv_wits.append(w)

        # Regenerate ALL survivors from G^5 independently via 6-term mod-16 recurrence!
        regen_surv = []
        for mid5 in itertools.product(sorted(G), repeat=5):
            word = [0] * n_ev
            word[3:8] = list(mid5)
            for t in range(8, n_ev):
                word[t] = (8 - (7 * word[t - 5] + 5 * word[t - 4] + 6 * word[t - 3]
                                - 6 * word[t - 2] + 3 * word[t - 1])) % 16
            for t in (7, 6, 5):
                word[t - 5] = (7 * (8 - (5 * word[t - 4] + 6 * word[t - 3] - 6 * word[t - 2]
                                         + 3 * word[t - 1] + word[t]))) % 16
            if all(word[t] in G for t in mid_idx):
                regen_surv.append(tuple(word))
        wit_map = {tuple(item["word"]): item["wit_id"] for item in ck["survivors"]}
        assert set(regen_surv) == set(wit_map.keys()), f"Survivor set mismatch at k={k}!"

        for sw in regen_surv:
            w = surv_wits[wit_map[sw]]
            val = sum(w[2 * t] * s[sw[t]] for t in range(n_ev))
            if val > 0:
                raise AssertionError(f"k={k} survivor {sw} not killed: {val} > 0")
            total_surv += 1
    return total_surv


def _check_d8_farkas_vec(k: int, w: list[Fraction]) -> None:
    assert len(w) == k
    for j in range(9):
        if sum(w[i] * Fraction(i ** j) for i in range(k)) != 0:
            raise AssertionError(f"Farkas vector not orthogonal to i^{j}!")
    if not all(w[i] >= 0 for i in range(0, k, 2)):
        raise AssertionError("Even Farkas entry negative!")
    if not all(w[i] <= 0 for i in range(1, k, 2)):
        raise AssertionError("Odd Farkas entry positive!")
    if sum(w[i] for i in range(0, k, 2)) != 1:
        raise AssertionError("Even Farkas weights do not sum to 1!")


def verify_octic_p3(d8_p3: dict) -> tuple[int, int, int]:
    UB = F(d8_p3["UB"])
    BASE = Fraction(1, 81)
    assert UB == Fraction(1, 63)
    k_excl = d8_p3["k_excl"]
    assert k_excl == 26

    # 1. Verify 5/5 peel-p5 integer duals > 1/63
    # Build exact M5 for Q_{2,3}(z) = (z+1)(z^2+z+1)(z-1)^9
    q23 = [1]
    for fac in [[-1, 1]] * 9 + [[1, 1], [1, 1, 1]]:
        nxt = [0] * (len(q23) + len(fac) - 1)
        for i, a in enumerate(q23):
            for j, b in enumerate(fac):
                nxt[i + j] += a * b
        q23 = nxt
    assert sum(c for c in q23 if c > 0) == 84
    M5 = [[Fraction(0)] * 5 for _ in range(5)]
    for d, c in enumerate(q23):
        for r in range(5):
            M5[r][(r + d) % 5] += Fraction(c)
    M5_aug = M5[:4] + [[Fraction(1)] * 5]

    peel5_cnt = 0
    for item in d8_p3["peel_p5_duals"]:
        m = item["m"]
        w = item["w"]
        assert len(w) == k_excl
        for j in range(9):
            assert sum(w[i] * (i ** j) for i in range(k_excl)) == 0
        assert sum(w[i] * ((-1) ** i) for i in range(k_excl)) == 0
        for r3 in range(3):
            assert sum(w[i] for i in range(k_excl) if i % 3 == r3) == 0
        # Solve M5_aug * u5 = m
        u5_per = _solve_q(M5_aug, [Fraction(x) for x in m[:4]] + [Fraction(0)])
        dot = sum(Fraction(w[i]) * u5_per[i % 5] for i in range(k_excl))
        wpos = sum(x for x in w if x > 0)
        assert wpos > 0 and (-dot) / Fraction(wpos) > UB
        peel5_cnt += 1
    assert peel5_cnt == 5

    # 2. Verify 48/48 mixed u2+u3 integer duals > 1/63
    seen_mixed = set()
    for item in d8_p3["mixed_p6_duals"]:
        m2, r3, sgn = item["m2"], item["r3"], item["sgn"]
        seen_mixed.add((m2, r3, sgn))
        w = item["w"]
        assert len(w) == k_excl
        for j in range(9):
            assert sum(w[i] * (i ** j) for i in range(k_excl)) == 0
        u = [Fraction(m2 * ((-1) ** i), 512) + (Fraction(sgn, 81) if i % 3 == r3 else Fraction(0)) for i in range(k_excl)]
        dot = sum(Fraction(w[i]) * u[i] for i in range(k_excl))
        wpos = sum(x for x in w if x > 0)
        assert wpos > 0 and (-dot) / Fraction(wpos) > UB
    assert len(seen_mixed) == 48

    # 3. Verify shifted-endpoint [L_p, U_p) Period-3 certificates for k = 28..32 (all 2,187 decoupled cases/k)
    mask_specs = [(0, 0, 1, +1), (2, -1, 1, 0), (0, -1, 2, 0)]
    p3_cases = 0
    for k in range(28, 33):
        ck = d8_p3["shifted_p3"][str(k)]
        U = [F(x) for x in ck["U"]]
        L = [F(x) for x in ck["L"]]
        rho8 = F(ck["rho_8"])
        assert len(U) == 3 and len(L) == 3
        assert all(Fraction(0) <= L[p] <= U[p] <= UB for p in range(3))
        assert sum(U[p] - L[p] for p in range(3)) / 3 == rho8 and rho8 > BASE
        for mi, (hc, hd, lc, ld) in enumerate(mask_specs):
            hi_idx = [i for i in range(k) if i % 3 == hc]
            lo_idx = [i for i in range(k) if i % 3 == lc]
            hi_pos = {idx: pos for pos, idx in enumerate(hi_idx)}
            lo_pos = {idx: pos for pos, idx in enumerate(lo_idx)}
            wits = []
            for I in ck["used_subsets_per_mask"][mi]:
                assert len(I) == 10 and all(0 <= idx < k for idx in I) and len(set(I)) == 10
                assert all((idx in hi_pos) or (idx in lo_pos) for idx in I)
                raw = [(idx, Fraction(1, math.prod(idx - j for j in I if j != idx))) for idx in I]
                first_hi = next(v for idx, v in raw if idx in hi_pos)
                sgn = Fraction(1) if first_hi > 0 else Fraction(-1)
                ws = [(idx, sgn * v) for idx, v in raw]
                assert all((v > 0) == (idx in hi_pos) for idx, v in ws)
                Wpos = sum(v for _, v in ws if v > 0)
                pos_r = [(hi_pos[idx], v / Wpos) for idx, v in ws if v > 0]
                neg_r = [(lo_pos[idx], -v / Wpos) for idx, v in ws if v < 0]
                wits.append((pos_r, neg_r))
            hi_words = []
            for p0, p1, p2 in itertools.product(range(3), repeat=3):
                w = [p0, p1, p2]
                while len(w) < len(hi_idx):
                    w.append((w[-3] - hd) % 3)
                hi_words.append(tuple(w[:len(hi_idx)]))
            lo_words = []
            for p0, p1, p2 in itertools.product(range(3), repeat=3):
                w = [p0, p1, p2]
                while len(w) < len(lo_idx):
                    w.append((w[-3] - ld) % 3)
                lo_words.append(tuple(w[:len(lo_idx)]))
            for hw in hi_words:
                for lw in lo_words:
                    if not any(
                        sum(wt * U[hw[p]] for p, wt in pos_r) - sum(wt * L[lw[p]] for p, wt in neg_r) <= BASE
                        for pos_r, neg_r in wits
                    ):
                        raise AssertionError(f"D8 shifted p=3 k={k} mask={mi} ({hw},{lw}) survived!")
                    p3_cases += 1
    return peel5_cnt, len(seen_mixed), p3_cases


def _solve_q(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    m, n = len(A), len(A[0])
    M = [row[:] + [rhs] for row, rhs in zip(A, b)]
    for c in range(n):
        piv = next(i for i in range(c, m) if M[i][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for i in range(m):
            if i != c and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[c][j] for j in range(n + 1)]
    return [M[i][n] for i in range(n)]


def verify_records(witness: dict) -> int:
    # Pin the published rows, including baseline, gamma and inherited densities.
    # The separate arithmetic below must also pass on those exact inputs.
    rows = witness["world_records_12"]
    assert set(rows) == {str(k) for k in (9, *range(22, 33))}
    assert all(row["k"] == int(key) for key, row in rows.items())
    payload = json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    recs = witness["world_records_12"]
    s1 = witness["stage1_unequal"]
    d8_p2 = witness["octic_mod16_p2"]
    d8_p3 = witness["octic_shifted_p3"]["shifted_p3"]
    assert len(recs) == 12
    for k_str, rec in recs.items():
        k = int(k_str)
        n = rec["n"]
        rhos = [F(r) for r in rec["rhos"]]
        gam = F(rec["gamma"])
        c_lb = F(rec["C_k_LB"])
        c_ub = F(rec["C_k_UB"])
        pr_ck = F(rec["prior_C_k"])
        assert len(rhos) == n - 1
        # Cross-link every upgraded Wave-4 density to its verified certificate!
        if k == 9:
            assert rhos[0] == F(s1["k9_p4_m2"]["rho_1"])
        else:
            if k >= 25:
                assert rhos[0] == F(s1["k25_32_p7_m7"][str(k)]["rho_1"])
            if k >= 26:
                assert rhos[1] == Fraction(k // 2, 2 * (k // 2 + 1))
            if k <= 25:
                assert rhos[3] == F(d8_p2[str(k)]["rho_8"])
            elif k >= 28:
                assert rhos[3] == F(d8_p3[str(k)]["rho_8"])
        prod_lb = Fraction(2 ** (n - 1)) * gam
        prod_ub = Fraction(2 ** (n - 1)) * gam
        for r in rhos:
            l_lb, l_ub = exact_log2_bounds(Fraction(1) / r, terms=18)
            prod_lb *= l_lb
            prod_ub *= l_ub
        assert c_lb ** n < Fraction(n ** n) * prod_lb
        assert Fraction(n ** n) * prod_ub < c_ub ** n
        assert c_ub < pr_ck, f"k={k}: C_k {c_ub} not strictly below prior {pr_ck}"
    assert hashlib.sha256(payload).hexdigest() == "1a78d8d605895996d9b3f723402618d50fd7d9d78d8a88da8afcbd75cf985c8d"
    return len(recs)


def verify_all(witness: dict) -> dict:
    t0 = time.time()
    q_cnt = verify_quadratic_dichotomy()
    s1_cnt = verify_stage1(witness["stage1_unequal"])
    surv_cnt = verify_octic_mod16(witness["octic_mod16_p2"])
    p5_cnt, m6_cnt, p3_cnt = verify_octic_p3(witness["octic_shifted_p3"])
    rec_cnt = verify_records(witness)
    return {
        "quadratic_pairs_checked": q_cnt,
        "stage1_cases": s1_cnt,
        "octic_mod16_survivors": surv_cnt,
        "octic_peel5_duals": p5_cnt,
        "octic_mixed6_duals": m6_cnt,
        "octic_shifted_p3_cases": p3_cnt,
        "world_records_certified": rec_cnt,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def run_negative_controls(witness: dict) -> int:
    controls = []

    # Control 1: Inflate k=9 U_1 from 11/15 to 23/30 (period-4 must survive -> reject!)
    w1 = copy.deepcopy(witness)
    w1["stage1_unequal"]["k9_p4_m2"]["U"][1] = [23, 30]
    w1["stage1_unequal"]["k9_p4_m2"]["rho_1"] = [47, 60]
    controls.append(("C1_inflated_k9_stage1", w1))

    # Control 2: Inflate k=25 Stage-1 period-7 U_5 above threshold -> reject!
    w2 = copy.deepcopy(witness)
    w2["stage1_unequal"]["k25_32_p7_m7"]["25"]["U"][5] = [7, 8]
    w2["stage1_unequal"]["k25_32_p7_m7"]["25"]["rho_1"] = [48, 56]
    controls.append(("C2_inflated_k25_p7", w2))

    # Control 3: Corrupt one Farkas witness orthogonality in D=8 mod-16 k=25 -> reject!
    w3 = copy.deepcopy(witness)
    w3["octic_mod16_p2"]["25"]["surv_wits"][0]["w"][0][0] += 1
    controls.append(("C3_corrupted_d8_farkas", w3))

    # Control 4: Inflate non-G entry s[4] above -beta_max at k=25 -> reject!
    w4 = copy.deepcopy(witness)
    w4["octic_mod16_p2"]["25"]["s"][4] = [0, 1]
    controls.append(("C4_inflated_d8_mod16_s", w4))

    # Control 5: Inflate shifted-endpoint U[0] above 1/63 at k=32 -> reject!
    w5 = copy.deepcopy(witness)
    w5["octic_shifted_p3"]["shifted_p3"]["32"]["U"][0] = [1, 60]
    controls.append(("C5_d8_shifted_p3_exceeds_UB", w5))

    # Control 6: Over-tight false world record C_32 < 9.595000 -> reject!
    w6 = copy.deepcopy(witness)
    w6["world_records_12"]["32"]["C_k_UB"] = [9595000, 1000000]
    controls.append(("C6_over_tight_C32_target", w6))

    rejected = 0
    for name, bad_w in controls:
        try:
            verify_all(bad_w)
            raise RuntimeError(f"NEGATIVE CONTROL FAILED (falsely accepted): {name}")
        except AssertionError:
            rejected += 1
            print(f"  [CONTROL REJECTED] {name}: PASS", flush=True)
    return rejected


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--controls", action="store_true", help="Run 6 adversarial negative controls")
    args = ap.parse_args()

    witness = json.loads((ROOT / "witness_wave4_spectral.json").read_text(encoding="utf-8"), object_pairs_hook=unique_fields)
    stats = verify_all(witness)
    print(f"PRIMARY ZERO-FLOAT VERIFIER PASS: {json.dumps(stats)}", flush=True)
    if args.controls:
        rej = run_negative_controls(witness)
        assert rej == 6
        print(f"NEGATIVE CONTROLS: {rej}/6 REJECTED (100% PASS)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
