# Wave 4 Spectral Unequal-Interval Cascade for Erdős Problem #142

**Author:** Alexander Stephen Donahue ([ORCID: 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, Washington, USA  
**Contact:** `0_0@0thernes.art` · [https://github.com/0thernes](https://github.com/0thernes)  
**Status:** Unrefereed research preprint (not peer reviewed). Erdős Problem #142 remains open.

## Headline Breakthroughs (Four New Theorems, Twelve New World-Record Bounds)

1. **Theorem 1 — Universal $D=2$ Quadratic $1/2$-Span Dichotomy & Linear-Threshold Collapse (`QuadraticHalfSpan.lean`):**
   - Every $p$-periodic component $u:\mathbb{Z}/p\mathbb{Z}\to\mathbb{R}$ of a degree-$2$ circle sequence with $\Delta^2 u_i = \theta - e_i$ ($e_i \in \{0,1\}$) and $\operatorname{span}(u) < 1/2$ MUST have minimal period $q \in \{1,2,3,5\}$.
   - Coupled with $4$-point interlacing divided differences, this collapses Lewis's quadratic threshold $K(2,r) = 5 + 3(A_r-1) \sim \frac{9}{\pi^2} r^2$ (`239` for $\rho_2 = 8/17$) to **linear $k = \max(26, 2r)$** (`32` for $\rho_2 = 8/17$, a **$7.47\times$ collapse**) with **fixed multiplier $M = 900$**, certifying $\rho_2(k) = \frac{\lfloor k/2 \rfloor}{2(\lfloor k/2 \rfloor + 1)} \to \frac{1}{2}$ at rate $O(1/k)$ for **every** $k \ge 26$.
2. **Theorem 2 — Stage-1 ($D=1$) All-Kill Unequal-Interval Laws (`Stage1Period4And7.lean`):**
   - Proves $\rho_1(9) = 23/30 = 0.766667 > 3/4$ ($m=2, M=12$; kills all 8 primitive period-$4$ modes, 32/32 cases) and $\rho_1(25..32) \in [2033/2352, 129141/148960] > 6/7$ ($m=7, M=420$; kills all 42 primitive period-$7$ modes, 16,464/16,464 cases) with zero linear-sum binning required.
3. **Theorem 3 — Octic ($D=8$) SNF Mod-16 Congruence & First Break of $1/256$ Below $K(8,\{2\})=26$ (`OcticMod16SNF.lean`):**
   - Proves the exact telescoping law $v_{2(s+1)} - v_{2s} = 256\binom{2s}{7}$ and shift-invariant 6-term mod-16 congruence $7p_{2s}+5p_{2s+2}+6p_{2s+4}-6p_{2s+6}+3p_{2s+8}+p_{2s+10} \equiv 8 \pmod{16}$ for **all** $s \in \mathbb{N}$.
   - Backward invertibility ($7 \cdot 7 \equiv 1 \pmod{16}$) compresses $16^5 = 1{,}048{,}576$ words to $48\text{--}1{,}024$ survivors, shattering O'Bryant's $1/256$ barrier across $k = 22, 23, 24, 25$ (up to **$+11.87\%$** at $k=25$).
4. **Theorem 4 — Self-Contained Octic Period-6 Exclusion & First Shifted-Endpoint $[L_p, U_p)$ Period-3 Certificates (`OcticShiftedPeriod3.lean`):**
   - Certifies 5/5 exact integer peel-$p=5$ duals ($>1/63$) and 48/48 exact integer mixed-$p_6$ duals ($>1/63$) at $k \ge 26$, then uses Lucas mod-3 decoupling and lifted lower endpoints $L_2 > 0$ to shatter Campaign 19's $1/81$ barrier across $k = 28, 29, 30, 31, 32$ (up to **$+5.99\%$** at $k=32$, 10,935 decoupled / 295,245 full words verified).

## Twelve New World-Record Rankin Constants ($k = 9$ and $k = 22\text{--}32$)

| $k$ | Prior Record (Source) | **Wave-4 $C_k$** | $\Delta C_k$ | Cut vs O'Bryant |
|---:|---:|---:|---:|---:|
| **9** | `8.544244` (Lewis 2026) | **`8.376154`** | `-0.168090` | `-25.96%` |
| **22** | `12.142403` (Wave 3) | **`12.136842`** | `-0.005561` | `-39.32%` |
| **23** | `11.904405` (Wave 3) | **`11.888772`** | `-0.015633` | `-40.56%` |
| **24** | `11.506644` (Wave 3) | **`11.464017`** | `-0.042627` | `-42.68%` |
| **25** | `11.344053` (Wave 3) | **`11.171934`** | `-0.172119` | `-44.14%` |
| **26** | `10.419738` (Wave 3) | **`10.265614`** | `-0.154124` | `-48.67%` |
| **27** | `10.419738` (Wave 3) | **`10.262410`** | `-0.157328` | `-48.69%` |
| **28** | `10.419738` (Wave 3) | **`10.242788`** | `-0.176950` | `-48.79%` |
| **29** | `10.419738` (Wave 3) | **`10.225851`** | `-0.193887` | `-48.87%` |
| **30** | `10.419738` (Wave 3) | **`10.210642`** | `-0.209096` | `-48.95%` |
| **31** | `10.419738` (Wave 3) | **`10.189471`** | `-0.230267` | `-49.05%` |
| **32** | `9.837145` (Wave 3) | **`9.595394`** | `-0.241751` | **`-52.02%`** |

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/references.bib`, `paper/figures/` — 10-page AMS-LaTeX preprint (0 warnings, 0 overfull hboxes) & 300-DPI figures.
- `dist/Donahue_2026_wave4_spectral_unequal_cascade.pdf`, `dist/arxiv_submission.tar.gz` — Frozen PDF and clean-room arXiv source tarball.
- `lean/` — Standalone zero-Mathlib Lean 4.35.0 formalization (`RatMath`, `QuadraticHalfSpan`, `Stage1Period4And7`, `OcticMod16SNF`, `OcticShiftedPeriod3`, `MainBounds`, `Challenge`, `Solution`, `PalomarChallenge`, `PalomarSolution`, `NonVacuity`, `AdversarialTests`, `VerifyAxioms`, `comparator.json`, `run_multi_kernel_audit.py`, `MULTI_KERNEL_AUDIT.json`).
- `witness_wave4_spectral.json`, `verify.py`, `verify_independent.py` — Exact rational witness JSON and dual zero-shared-code zero-float verifiers (`12/12` controls rejected).
- `CLAIMS.md`, `LIMITATIONS.md`, `STATEMENT_FIDELITY.md`, `REPLICATION.md`, `VERIFICATION_RECEIPT.txt`, `CHECKSUMS.sha256`, `formalization.yaml`, `CITATION.cff`, `.zenodo.json`.

## License

Code and Lean 4 formalization: Apache-2.0 (`LICENSE`). Manuscript and documentation: CC-BY-4.0 (`LICENSE-DOCS`).
