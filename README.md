# Progression-free sets and unequal intervals

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Claim-by-claim evidence](CLAIMS.md) · [Reproduction](REPLICATION.md) · [Limitations](LIMITATIONS.md)

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · Unrefereed preprint, revised 20 December 2026 with AI assistance.

The Wave 4 study considers Rankin-type lower bounds for $r_k(N)$, the largest size of a subset of $[0,N)$ avoiding nonconstant arithmetic progressions of length $k$. The paper combines a periodic decomposition, interpolation and finite checks of unequal intervals. The analytic transfer to a bound for $r_k(N)$ depends on the stated hypotheses and cited results. The [Lean code](lean/Wave4Spectral) covers the arithmetic described below. Erdős problem 142 asks for an asymptotic formula. That asymptotic remains open.

## What can be checked here

* **Quadratic rows.** The paper reduces a real periodic sequence with binary second differences up to a constant and span below $1/2$ to the possible periods $1,2,3,5$. [Lean](lean/Wave4Spectral/QuadraticHalfSpan.lean) checks the integer cases after reduction, including the two obstruction estimates, interpolation identity and threshold arithmetic. For $r=16$, $\sum_{p\le16}\varphi(p)=80$. Thus the earlier formula gives $5+3(80-1)=242$. The restricted-frequency argument uses 32 positions at this parameter, with multiplier 900.
* **Linear and octic rows.** [Stage 1](lean/Wave4Spectral/Stage1Period4And7.lean) checks 32 and 16,464 cases. The [modulo-16 calculation](lean/Wave4Spectral/OcticMod16SNF.lean) reduces the search at lengths 22 through 25. The [shifted-endpoint calculation](lean/Wave4Spectral/OcticShiftedPeriod3.lean) uses 10,935 residue pairs representing 295,245 completions by independence.
* **Period five.** The [separate Python check](check_peel.py) solves all 50 nonzero zero-sum masks on the 26 sites. The five stored certificates use four distinct dual vectors. Their worst-case ratio is $1106273/29866850>1/63$. Allowing 16 distinct placements inside the same window gives $1/25$. These are finite computations under the decomposition and integrality hypotheses.
* **Coefficients.** [Lean](lean/Wave4Spectral/MainBounds.lean) evaluates rational expressions. The [tests](test_evidence.py) match the twelve rows to the inputs in the Lean source. Real logarithms require the error bounds in the paper and a correct implementation of those bounds.

## Fixed numerical comparisons

The table reports upper endpoints for the coefficient expression under the chosen inputs. Smaller values give stronger lower bounds when the same transfer theorem applies. Column four compares displayed endpoints. The last column uses the O'Bryant baseline. Neither difference measures the gain in set size at a specified length.

| $k$ | Fixed comparison | **Wave-4 $C_k$** | $\Delta C_k$ | Change vs O'Bryant |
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

These are comparisons with specified earlier values. The pinned Lewis collection reports smaller coefficients for both [$k=9$](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/COMPARISON.md) (8.3622849327) and [$k=32$](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/higher-k-lifts/main.tex) (9.098392). The $k=9$ baseline above comes from the [periodic components paper](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/periodic-lifts/main.tex). No comparison here establishes priority. Historical identifiers containing the word “record” are retained to keep proof and data references stable.

## Changing one input at length 32

Keeping Lewis's first three parameters and terminal factor fixed, the [rational interval calculation](check_comparison.py) gives $9.098391753<B<9.098391754$ with his octic input. Substituting the Wave 4 octic input gives **$9.079610771988<B<9.079610771989$**. The [supplementary Lean check](lean/Comparison.lean) verifies the two rational tests at 9.079610 and 9.079611. The paper gives the formula and error bound. Inferring an improved construction for $r_{32}(N)$ would require a proof that the lifting steps can be combined.

## Replay and attribution

Use the [replication guide](REPLICATION.md) to check all distributed hashes, run the two Python verifiers, check the period-five phases and audit the 35 named Lean reports. [Citation](CITATION.cff) · [Code under Apache-2.0](LICENSE) · [Manuscript and documentation under CC BY 4.0](LICENSE-DOCS).

Cite a specific revision. The original tagged edition and its external checker receipts predate these corrections.
