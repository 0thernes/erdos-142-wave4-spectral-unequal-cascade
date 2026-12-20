# Reproducing Wave 4

Use Python 3.12, elan and the version in [lean-toolchain](lean/lean-toolchain). No Mathlib or third-party Python modules are needed for verification. Start at the repository root of a clean checkout.

~~~bash
sha256sum --strict --check CHECKSUMS.sha256
python3 verify.py --controls
python3 verify_independent.py --controls
python3 check_peel.py
python3 check_comparison.py
python3 -m unittest -v test_evidence
python3 audit_evidence.py
~~~

Both verifiers must reject six controls each. They refuse optimized Python because it disables assertions. The tests check malformed input, all twelve Lean input rows, the totient calculation and the dependency parser. The period-five computation prints the exact minima on all 50 masks and two rejected controls. The audit compares the five files in the archive with the distributed sources, checks both PDFs agree, builds the pinned Lean project and verifies 35 original reports and one separate comparison report against an allowlist of propext, Classical.choice and Quot.sound.

To rebuild the manuscript, use a fresh copy and run the following from the root.

~~~bash
tectonic --untrusted paper/main.tex
~~~

The three figure inputs are included. Regenerating them with Python requires NumPy and Matplotlib. PDF metadata, fonts and plotting versions can affect the resulting bytes. Compare the mathematical content after rebuilding. Verify published hashes before rebuilding. A hash by itself gives no evidence about the identity of the author.

The [source archive](dist/arxiv_submission.tar.gz) contains the LaTeX, bibliography and three figures. Its name records a packaging format and implies no submission. The [earlier receipt](VERIFICATION_RECEIPT.txt) records a historical run.
