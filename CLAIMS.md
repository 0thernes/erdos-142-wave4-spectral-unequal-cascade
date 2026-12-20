# Claims and evidence

The written arguments appear in the [paper](paper/main.pdf). The assumptions and evidence apply separately to each row.

| ID | Statement | Direct evidence | Additional argument |
|---|---|---|---|
| C1 | Under the binary second-difference and strict span hypotheses, the minimal period is in $\{1,2,3,5\}$. | [Integer alternatives and scaled displacements](lean/Wave4Spectral/QuadraticHalfSpan.lean) | The paper passes from the real orbit to coprime steps. The case split alone allows two obstruction alternatives. |
| C2 | For $k\ge26$ the quadratic parameter uses $r=\lfloor k/2\rfloor$ and $M=900$. | [Integer interpolation and length inequalities](lean/Wave4Spectral/QuadraticHalfSpan.lean) | Real interpolation, decomposition, moment binning and transfer belong to the written argument. |
| C3 | Periods four and seven are excluded in the specified Stage 1 tests. | [Interpolation and finite evaluations](lean/Wave4Spectral/Stage1Period4And7.lean) | The model of circle rows and the consequences for the construction require the paper. |
| C4 | A modulo-16 recurrence reduces the octic test at $22\le k\le25$. | [Binomial identities and finite checks](lean/Wave4Spectral/OcticMod16SNF.lean) | Connecting the integer labels to real points and binning is analytic. |
| C5 | The chosen duals exclude the tested period-five and mixed modes. Shifted endpoints give the period-three checks. | [Lean components](lean/Wave4Spectral/OcticShiftedPeriod3.lean), [all 50 period-five phases in Python](check_peel.py) | The phase check assumes the displayed decomposition and integrality. Each checked residue pair represents 27 possible completions. |
| C6 | Twelve coefficient expressions lie below fixed rational endpoints. | [Rational comparisons](lean/Wave4Spectral/MainBounds.lean) and [row tests](test_evidence.py) | Real logarithm estimates, inherited inputs and analytic composition are separate obligations. Strict inequalities between selected rational constants do not compare all constructions. |
| C7 | Substituting the octic parameter into Lewis's length-32 expression decreases it. | [Exact interval check](check_comparison.py) and [rational Lean tests](lean/Comparison.lean) | Compatibility of the lift hypotheses remains open here. |

[Statement details](STATEMENT_FIDELITY.md) · [Limitations](LIMITATIONS.md) · [Replay](REPLICATION.md)
