#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate 3 publication-grade 300-DPI figures for the Wave 4 Spectral Unequal-Interval Cascade paper."""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def F(p: list[int]) -> float:
    return p[0] / p[1]


def fig1_world_records(w: dict) -> None:
    recs = w["world_records_12"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), gridspec_kw={"width_ratios": [1.25, 1.0]})

    # Left: Tier-5 k = 17..32 (O'Bryant 20.0 vs Wave 3 vs Wave 4)
    ks_all = list(range(17, 33))
    w3_t5 = {
        17: 12.809293, 18: 12.780491, 19: 12.450038, 20: 12.416063, 21: 12.142960,
        22: 12.142403, 23: 11.904405, 24: 11.506644, 25: 11.344053,
        26: 10.419738, 27: 10.419738, 28: 10.419738, 29: 10.419738, 30: 10.419738, 31: 10.419738, 32: 9.837145,
    }
    w4_t5 = {k: (F(recs[str(k)]["C_k_UB"]) if str(k) in recs else w3_t5[k]) for k in ks_all}

    ax1.axhline(20.0, color="#94a3b8", ls="--", lw=1.2, label="O'Bryant (2011): $C_k = 20.000$")
    ax1.axhline(10.0, color="#f59e0b", ls=":", lw=1.2, label="Sub-10.0 milestone")
    ax1.plot(ks_all, [w3_t5[k] for k in ks_all], "s--", color="#475569", lw=1.6, ms=4.5, label="Wave 3 (0TH-2026-057)")
    ax1.plot(ks_all, [w4_t5[k] for k in ks_all], "o-", color="#0f766e", lw=2.2, ms=5.5, label="Wave 4 (this work)")

    # Shade improvement region k=22..32
    ks_imp = list(range(22, 33))
    ax1.fill_between(ks_imp, [w4_t5[k] for k in ks_imp], [w3_t5[k] for k in ks_imp],
                     color="#14b8a6", alpha=0.22, label="Wave-4 sharpening ($k=22\\text{–}32$)")

    ax1.annotate(
        f"$C_{{32}} < {w4_t5[32]:.4f}$\n($-52.02\\%$ vs O'Bryant)",
        xy=(32, w4_t5[32]), xytext=(25.8, 8.95),
        fontsize=8.2, fontweight="bold", color="#0f766e",
        arrowprops=dict(arrowstyle="->", color="#0f766e", lw=1.1),
        bbox=dict(boxstyle="round,pad=0.25", fc="#f0fdfa", ec="#0f766e", lw=0.8),
    )
    ax1.annotate(
        "Linear $D{=}2$ collapse\n+ $D{=}1$ p7 + shifted $D{=}8$ p3",
        xy=(26, w4_t5[26]), xytext=(18.6, 10.65),
        fontsize=7.8, color="#0369a1",
        arrowprops=dict(arrowstyle="->", color="#0369a1", lw=1.0),
    )
    ax1.set_title("(a) Tier-5 ($n=5$, $k=17\\text{–}32$) Rankin Exponent Progression")
    ax1.set_xlabel("Progression length $k$")
    ax1.set_ylabel("Certified upper bound on $C_k$ (smaller is stronger)")
    ax1.set_xlim(16.6, 32.6)
    ax1.set_ylim(8.5, 14.2)
    ax1.grid(alpha=0.25, ls=":")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Right: All 12 Wave-4 drops (-Delta C_k) including k = 9!
    ks_12 = [9] + list(range(22, 33))
    drops = [F(recs[str(k)]["prior_C_k"]) - F(recs[str(k)]["C_k_UB"]) for k in ks_12]
    colors = ["#be123c" if k == 9 else ("#2563eb" if k <= 25 else "#0f766e") for k in ks_12]
    x_pos = np.arange(len(ks_12))
    bars = ax2.bar(x_pos, drops, color=colors, width=0.68, edgecolor="#1e293b", lw=0.6)
    for bar, d, k in zip(bars, drops, ks_12):
        ax2.text(bar.get_x() + bar.get_width() / 2, d + 0.005, f"-{d:.3f}",
                 ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#0f172a")
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels([str(k) for k in ks_12])
    ax2.set_title("(b) Absolute Constant Drop $-\\Delta C_k$ Across All 12 Comparisons")
    ax2.set_xlabel("Progression length $k$ (red: vs Lewis; blue/teal: vs Wave 3)")
    ax2.set_ylabel("Improvement $C_k^{\\mathrm{prior}} - C_k^{\\mathrm{Wave\\,4}}$")
    ax2.set_ylim(0, max(drops) * 1.18)
    ax2.grid(axis="y", alpha=0.25, ls=":")

    # Custom legend patches on right panel
    from matplotlib.patches import Patch
    handles = [
        Patch(fc="#be123c", ec="#1e293b", label="$k=9$ ($D{=}1$ $m{=}2$ vs Lewis)"),
        Patch(fc="#2563eb", ec="#1e293b", label="$k=22\\text{–}25$ ($D{=}8$ mod-16 + $D{=}1$ p7)"),
        Patch(fc="#0f766e", ec="#1e293b", label="$k=26\\text{–}32$ ($D{=}2$ collapse + $D{=}1$ p7 + $D{=}8$ p3)"),
    ]
    ax2.legend(handles=handles, loc="upper left", fontsize=7.6, frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_wave4_world_records.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def fig2_quadratic_collapse() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.2))

    # Left: Exact minimum span(u) for coprime D=2 periodic modes vs period q = 2..25
    qs = list(range(2, 26))
    min_spans = []
    for q in qs:
        best = 10.0
        for a in range(1, q // 2 + 1):
            if math.gcd(a, q) != 1:
                continue
            # Build exact mean-zero equally spaced orbit v in (-1/2, 1/2)
            # Start at v_0 = (q-1)/(2q), step +a/q mod 1 into (-1/2, 1/2)
            v = []
            cur = Fraction(q - 1, 2 * q)
            for _ in range(q):
                v.append(cur)
                nxt = cur + Fraction(a, q)
                if nxt >= Fraction(1, 2):
                    nxt -= 1
                cur = nxt
            u = [Fraction(0)]
            for vi in v[:-1]:
                u.append(u[-1] + vi)
            sp = float(max(u) - min(u))
            if sp < best:
                best = sp
        min_spans.append(best)

    surv_q = [q for q, sp in zip(qs, min_spans) if sp < 0.5 - 1e-12]
    surv_s = [sp for sp in min_spans if sp < 0.5 - 1e-12]
    kill_q = [q for q, sp in zip(qs, min_spans) if sp >= 0.5 - 1e-12]
    kill_s = [sp for sp in min_spans if sp >= 0.5 - 1e-12]

    ax1.axhline(0.5, color="#dc2626", ls="--", lw=1.4, label="Half-span barrier $\\mathrm{span}(u) = 1/2$")
    q_odd = np.array([q for q in qs if q >= 7 and q % 2 == 1])
    ax1.plot(q_odd, 1.0 - 3.0 / q_odd, ":", color="#64748b", lw=1.3, label="Odd upper-step lower bound $1 - 3/q$")
    ax1.scatter(kill_q, kill_s, color="#dc2626", s=38, zorder=4, label="Eliminated ($q \\notin \\{1,2,3,5\\}$)")
    ax1.scatter(surv_q, surv_s, color="#0f766e", s=72, marker="D", zorder=5, edgecolor="#042f2e", lw=0.8,
                label="ONLY survivors ($q \\in \\{2, 3, 5\\}$)")
    for q, sp, lbl in [(2, 0.25, "$q=2$\n($1/4$)"), (3, 1/3, "$q=3$\n($1/3$)"), (5, 0.4, "$q=5$\n($2/5$)")]:
        ax1.annotate(lbl, xy=(q, sp), xytext=(q + 0.6, sp - 0.08), fontsize=8.0, fontweight="bold", color="#0f766e")
    ax1.annotate("$q=4$: $1/2$", xy=(4, 0.5), xytext=(2.8, 0.555), fontsize=7.8, color="#dc2626")
    ax1.annotate("$q=7$: $4/7$", xy=(7, 4/7), xytext=(8.5, 0.545), fontsize=7.8, color="#dc2626",
                 arrowprops=dict(arrowstyle="->", color="#dc2626", lw=0.7))
    ax1.set_title("(a) Universal $D=2$ Quadratic $1/2$-Span Dichotomy")
    ax1.set_xlabel("Minimal period $q$")
    ax1.set_ylabel("Minimum possible $\\mathrm{span}(u) = \\max u - \\min u$")
    ax1.set_xlim(1.3, 25.8)
    ax1.set_ylim(0.15, 0.95)
    ax1.grid(alpha=0.25, ls=":")
    ax1.legend(loc="lower right", fontsize=7.8, frameon=True, framealpha=0.92)

    # Right: Threshold K(2, r) vs Linear Collapse max(26, 2r) for r = 2..50
    rs = np.arange(2, 51)
    def phi(n: int) -> int:
        return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)
    A = np.cumsum([phi(p) for p in range(1, 51)])
    K_quad = [5 + 3 * (A[r - 1] - 1) for r in rs]
    K_lin = [max(26, 2 * r) for r in rs]

    ax2.plot(rs, K_quad, "-", color="#dc2626", lw=2.0, label="Baseline $K(2, r) = 5 + 3(A_r - 1) \\sim \\frac{9}{\\pi^2} r^2$")
    ax2.plot(rs, K_lin, "-", color="#0f766e", lw=2.2, label="Wave 4 (Thm. 1): $k = \\max(26, 2r)$ ($M = 900$ fixed)")
    ax2.fill_between(rs, K_lin, K_quad, where=(np.array(K_quad) > np.array(K_lin)), color="#14b8a6", alpha=0.18)

    ax2.scatter([16], [K_quad[14]], color="#dc2626", s=45, zorder=5)
    ax2.scatter([16], [32], color="#0f766e", s=55, zorder=5)
    ax2.annotate("$\\rho_2 = 8/17$ ($r=16$):\n$242 \\to 32$ ($7.5625\\times$ collapse)",
                 xy=(16, 32), xytext=(22, 22), fontsize=8.0, fontweight="bold", color="#0f766e",
                 arrowprops=dict(arrowstyle="->", color="#0f766e", lw=1.1),
                 bbox=dict(boxstyle="round,pad=0.25", fc="#f0fdfa", ec="#0f766e", lw=0.8))
    ax2.annotate(f"$r=50$: ${K_quad[-1]} \\to 100$\n($23.2\\times$ collapse)",
                 xy=(50, 100), xytext=(30, 320), fontsize=8.0, color="#0369a1",
                 arrowprops=dict(arrowstyle="->", color="#0369a1", lw=1.0))

    ax2.set_yscale("log")
    ax2.set_title("(b) Quadratic-to-Linear Threshold Collapse ($k \\geq 26$)")
    ax2.set_xlabel("Dirichlet denominator $r$ ($\\rho_2 = r / (2r+2)$)")
    ax2.set_ylabel("Required progression length $k$ (log scale)")
    ax2.set_xlim(2, 51)
    ax2.grid(alpha=0.25, ls=":", which="both")
    ax2.legend(loc="upper left", fontsize=7.8, frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_quadratic_halfspan_collapse.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def fig3_octic_profiles(w: dict) -> None:
    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(12.6, 4.1), gridspec_kw={"width_ratios": [1.35, 1.0, 0.95]})

    # Panel (a): Octic D=8 mod-16 optimal profile at k = 25 (U_p = (1 + s_p)/256)
    ck25 = w["octic_mod16_p2"]["25"]
    s25 = [F(x) for x in ck25["s"]]
    U25 = [(1.0 + sv) / 256.0 * 1000.0 for sv in s25]
    G25 = set(ck25["G"])
    res_idx = np.arange(16)
    bar_cols = ["#0f766e" if r in G25 else "#64748b" for r in res_idx]
    ax1.bar(res_idx, U25, color=bar_cols, width=0.72, edgecolor="#0f172a", lw=0.6)
    ax1.axhline(1000.0 / 256.0, color="#dc2626", ls="--", lw=1.3, label="O'Bryant $1/256$")
    ax1.axhline(F(ck25["rho_8"]) * 1000.0, color="#0f766e", ls="-.", lw=1.4,
                label=f"Wave-4 mean ($+11.87\\%$)")
    ax1.axhline(1000.0 / 128.0, color="#94a3b8", ls=":", lw=1.0, label="Ceiling $1/128$")
    ax1.set_xticks(res_idx)
    ax1.set_title("(a) $D=8$ Mod-16 Profile ($k=25$)")
    ax1.set_xlabel("Residue $p \\in \\mathbb{Z}/16\\mathbb{Z}$ (teal: $G=\\{0..3\\}$)")
    ax1.set_ylabel("Upper cap $U_p$ ($\\times 10^{-3}$)")
    ax1.set_ylim(0, 9.6)
    ax1.grid(axis="y", alpha=0.25, ls=":")
    ax1.legend(loc="upper right", fontsize=7.6, frameon=True, framealpha=0.95)

    # Panel (b): Octic D=8 Shifted-Endpoint [L_p, U_p) Period-3 at k = 32 (ZERO overlap!)
    p3 = w["octic_shifted_p3"]["shifted_p3"]
    ck32 = p3["32"]
    U32 = [F(x) * 1000.0 for x in ck32["U"]]
    L32 = [F(x) * 1000.0 for x in ck32["L"]]
    heights = [u - l for u, l in zip(U32, L32)]

    x_p = np.array([0, 1, 2])
    ax2.bar(x_p, heights, bottom=L32, width=0.58, color=["#0f766e", "#2563eb", "#7c3aed"],
            edgecolor="#0f172a", lw=0.8, alpha=0.88)
    for p in range(3):
        if p == 1:
            ax2.text(p, 7.6, f"$[{L32[p]:.2f},\\,{U32[p]:.2f})$\nlen ${heights[p]:.2f}$",
                     ha="center", va="center", fontsize=6.5, fontweight="bold", color="#ffffff")
        else:
            ax2.text(p, U32[p] + 0.35, f"$[{L32[p]:.2f},\\,{U32[p]:.2f})$\nlen ${heights[p]:.2f}$",
                     ha="center", va="bottom", fontsize=7.4, fontweight="bold", color="#0f172a")
    ax2.annotate("Lifted $L_2 = 3.99$\n(kills single mask)",
                 xy=(2, 3.99), xytext=(0.75, 1.3),
                 fontsize=7.3, color="#7c3aed", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#7c3aed", lw=1.0),
                 bbox=dict(boxstyle="round,pad=0.2", fc="#f5f3ff", ec="#7c3aed", lw=0.7))

    ax2.axhline(1000.0 / 63.0, color="#94a3b8", ls=":", lw=1.1, label="Ceiling $1/63$")
    ax2.axhline(1000.0 / 81.0, color="#dc2626", ls="--", lw=1.3, label="Prior $1/81$")
    ax2.axhline(F(ck32["rho_8"]) * 1000.0, color="#0f766e", ls="-.", lw=1.4, label="Wave-4 ($+6.00\\%$)")
    ax2.set_xticks(x_p)
    ax2.set_xticklabels(["$p=0$", "$p=1$", "$p=2$"])
    ax2.set_xlim(-0.55, 2.55)
    ax2.set_ylim(0, 23.2)
    ax2.set_title("(b) $D=8$ Shifted $[L_p, U_p)$ ($k=32$)")
    ax2.set_xlabel("Residue $p \\in \\mathbb{Z}/3\\mathbb{Z}$")
    ax2.set_ylabel("Interval $[L_p, U_p)$ ($\\times 10^{-3}$)")
    ax2.grid(axis="y", alpha=0.25, ls=":")
    ax2.legend(loc="upper center", ncol=2, fontsize=7.1, frameon=True, framealpha=0.95)

    # Panel (c): Dedicated clean bar chart of ALL 9 octic Wave-4 gains (k=22–25 vs 1/256 & k=28–32 vs 1/81)!
    ks_all = [22, 23, 24, 25, 28, 29, 30, 31, 32]
    gains = (
        [(F(w["octic_mod16_p2"][str(k)]["rho_8"]) * 256.0 - 1.0) * 100.0 for k in (22, 23, 24, 25)] +
        [(F(p3[str(k)]["rho_8"]) * 81.0 - 1.0) * 100.0 for k in (28, 29, 30, 31, 32)]
    )
    cols3 = ["#2563eb"] * 4 + ["#0f766e"] * 5
    xp3 = np.arange(len(ks_all))
    bars3 = ax3.bar(xp3, gains, color=cols3, width=0.66, edgecolor="#0f172a", lw=0.6)
    for b, g in zip(bars3, gains):
        ax3.text(b.get_x() + b.get_width() / 2, g + 0.25, f"+{g:.1f}%",
                 ha="center", va="bottom", fontsize=7.0, fontweight="bold", color="#0f172a")
    ax3.axvline(3.5, color="#94a3b8", ls="--", lw=1.0)
    ax3.set_xticks(xp3)
    ax3.set_xticklabels([str(k) for k in ks_all])
    ax3.set_ylim(0, 14.2)
    ax3.set_title("(c) Octic Density Gains ($\\rho_8$)")
    ax3.set_xlabel("$k$ (blue: vs $1/256$; teal: vs $1/81$)")
    ax3.set_ylabel("Relative gain over prior $\\rho_8$ (%)")
    ax3.grid(axis="y", alpha=0.25, ls=":")

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_octic_mod16_and_shifted_p3.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    w = json.loads((ROOT / "witness_wave4_spectral.json").read_text(encoding="utf-8"))
    fig1_world_records(w)
    fig2_quadratic_collapse()
    fig3_octic_profiles(w)
    print("Generated all 3 Wave-4 figures at 300 DPI in paper/figures/", flush=True)


if __name__ == "__main__":
    main()
