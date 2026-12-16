# Replication Guide

Every mathematical claim, certificate, figure, PDF, and formal Lean 4 proof in this repository is 100% reproducible from source.

## 1. Dual Zero-Float Pure-Stdlib Python Verification (Zero External Packages Needed)

```bash
python verify.py --controls
python verify_independent.py --controls
```

- `verify.py --controls`: verifies all 4 theorem families, 18-term rational `atanh` bounds for all 12 world records, and rejects `6/6` adversarial negative controls (~1.5s).
- `verify_independent.py --controls`: zero `import math`, exact polynomial long division over $\mathbb{Z}[z]$, brute-force verification over all `4,194,304` mod-16 words and `295,245` full mod-3 words, big-integer repeated-squaring $\log_2$ brackets, and rejects `6/6` blind negative controls (~0.3s).

## 2. Standalone Zero-Mathlib Lean 4.35.0 Build & Strict Axiom Audit

Requires `elan` with toolchain `leanprover/lean4:v4.35.0` (automatically read from `lean/lean-toolchain`):

```bash
cd lean
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
```

## 3. Multi-Kernel Export Audit + Live Tamper Test

If `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, and `nanoda_bin` are installed in the toolchain bin directory:

```bash
python lean/run_multi_kernel_audit.py
```

## 4. Regenerate Witness JSON, Figures, and Manuscript PDF (Optional)

Requires `numpy`, `scipy`, `matplotlib`, and `tectonic`:

```bash
python scripts/generate_wave4_witness.py
python scripts/gen_wave4_figures.py
cd paper && tectonic main.tex
```

## 5. Verify Cryptographic Checksums

```bash
sha256sum -c CHECKSUMS.sha256
```
