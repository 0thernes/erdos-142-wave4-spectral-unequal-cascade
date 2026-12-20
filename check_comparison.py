#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Enclose the mixed k=32 numerical expression with exact rational arithmetic.

The first three factors and gamma are from Z. J. Lewis, higher-k-lifts,
https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/higher-k-lifts/main.tex#L290
We compare the tabulated fourth factor to the Wave 4 octic input.
No claim about admissibility, transfer or priority is tested here.
"""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path

BASE = (F(8, 9), F(1, 2), F(1, 5))
GAMMA = F(1, 2)
OCTIC_LEWIS = F(3039721, 243000000)
OCTIC_WAVE4 = F(247313, 18900000)


def ln_unit(x):
    """For 1 <= x <= 2, write ln(x) = -ln(1-z), z = 1-1/x.

    Integrating the geometric series on [0,z] gives the sum of z^j/j
    from j=1 onward. After 64 terms, bound every remaining denominator
    below by 65 and sum the resulting geometric series. Thus this uses
    a different expansion from the Lean rational atanh calculation.
    """
    if not F(1) <= x <= F(2):
        raise ValueError("Logarithm reduction failed")
    z = 1 - F(1) / x
    lower = sum(z**j / j for j in range(1, 65))
    return lower, lower + z**65 / (65 * (1 - z))


LN2_LO, LN2_HI = ln_unit(F(2))


def log2_inverse(rho):
    if not F(0) < rho < F(1):
        raise ValueError("Expected an input strictly between zero and one")
    t = F(1) / rho
    exponent = 0
    while t >= 2:
        exponent += 1
        t /= 2
    lo, hi = ln_unit(t)
    return exponent + lo / LN2_HI, exponent + hi / LN2_LO


def fifth_power(octic):
    """Enclose 5^5 * 16 * gamma * product(log2(1/rho)) directly."""
    lo = hi = 5**5 * 16 * GAMMA
    for rho in (*BASE, octic):
        low, high = log2_inverse(rho)
        if not 0 < low <= high:
            raise ValueError("Invalid log bounds")
        lo *= low
        hi *= high
    return lo, hi


def check_interval(octic, lower, upper):
    lo, hi = fifth_power(octic)
    if not F(lower)**5 < lo <= hi < F(upper)**5:
        raise ValueError("Fifth-power comparisons failed")


def main(witness):
    data = json.loads(witness.read_bytes())
    stage = data["octic_shifted_p3"]["shifted_p3"]["32"]
    row = data["world_records_12"]["32"]
    if (F(*stage["rho_8"]) != OCTIC_WAVE4 or F(*row["rhos"][3]) != OCTIC_WAVE4
            or F(*row["gamma"]) != GAMMA):
        raise ValueError("Wave 4 input mismatch")

    check_interval(OCTIC_LEWIS, "9.098391753", "9.098391754")
    check_interval(OCTIC_WAVE4, "9.079610", "9.079611")
    check_interval(OCTIC_WAVE4, "9.079610771988", "9.079610771989")
    print("Lewis k=32 expression in (9.098391753, 9.098391754)")
    print("Mixed k=32 expression in (9.079610771988, 9.079610771989)")

    # Negative control using the unmodified table with the mixed bracket.
    try:
        check_interval(OCTIC_LEWIS, "9.079610", "9.079611")
    except ValueError as error:
        if str(error) != "Fifth-power comparisons failed":
            raise
        print("Rejected the unmodified octic input for the mixed bracket")
    else:
        raise ValueError("Negative control unexpectedly passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", nargs="?", type=Path, default=Path("witness_wave4_spectral.json"))
    main(parser.parse_args().witness)
