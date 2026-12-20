#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check every period-five phase on the actual 26-position window.

The finite input is the list of five integer duals in the Wave 4 witness.
Let E denote forward shift, Q=(E-1)^9 (E+1) (E^2+E+1), and suppose
y=P+u2+u3+u5 where deg(P)<=8 and uj has period j. Assume Q(E)y
is integral and all y_i lie in [0,1/63). Q annihilates P,u2,u3.
Its positive and negative masses are both 84. Thus m=Q(E)u5 has
entries in {-1,0,1} since 84/63<2. It sums to zero over one period.
All five entries can be read on this window since deg(Q)=12.

For each of the 50 nonzero m, solve for the unique mean-zero u5.
Any checked w annihilates P,u2,u3, has sum zero, and has positive mass
W>0. A row in the interval must satisfy |w.y|=|w.u5|<W/63.
We exhibit a contradiction for each m, including every cyclic phase.
The remaining m=0 implies u5=0 after mean normalization.

These computations are conditional on the stated decomposition and
integrality. They establish no general circle lifting or transfer theorem.
"""

import argparse
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

K = 26
N = 5
LIMIT = F(1, 63)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def operator_matrix():
    coefficients = [1]
    for factor in [[-1, 1]] * 9 + [[1, 1], [1, 1, 1]]:
        out = [0] * (len(coefficients) + len(factor) - 1)
        for i, a in enumerate(coefficients):
            for j, b in enumerate(factor):
                out[i + j] += a * b
        coefficients = out
    mass = sum(x for x in coefficients if x > 0)
    require(sum(coefficients) == 0 and mass == 84 and mass * LIMIT < 2,
            "unexpected operator masses")
    require(len(coefficients) + N - 1 <= K, "insufficient observation window")
    matrix = [[0] * N for _ in range(N)]
    for i, row in enumerate(matrix):
        for shift, value in enumerate(coefficients):
            row[(i + shift) % N] += value
    require(matrix[0] == [25, 0, -25, 50, -50], "incorrect period-five operator")
    return matrix


def solve(matrix, m):
    # Replace the redundant fifth row by the zero-mean condition.
    rows = [list(map(F, matrix[i] + [m[i]])) for i in range(N - 1)]
    rows.append([F(1)] * N + [F(0)])
    for j in range(N):
        pivot = next((r for r in range(j, N) if rows[r][j]), None)
        require(pivot is not None, "singular mean-zero system")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(N):
            if i != j:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[j])]
    u = tuple(row[-1] for row in rows)
    require(sum(u) == 0, "mean constraint failed")
    require(all(sum(x * y for x, y in zip(row, u)) == target
                for row, target in zip(matrix, m)), "inconsistent period-five system")
    return u


def check_dual(w):
    require(len(w) == K and all(type(x) is int for x in w), "bad dual length or type")
    for j in range(9):
        require(sum(x * i ** j for i, x in enumerate(w)) == 0, f"moment {j} is nonzero")
    for d in (2, 3):
        require(all(sum(w[r::d]) == 0 for r in range(d)), f"period-{d} residual")
    mass = sum(x for x in w if x > 0)
    require(mass > 0, "zero dual")
    return mass


def placements(w):
    # Translation and reversal preserve the polynomial degree and permute
    # residue classes. Place the full nonzero support inside [0,K-1].
    # No coefficient wraps around the endpoints. Check every placed vector.
    support = [i for i, x in enumerate(w) if x]
    block = w[min(support):max(support) + 1]
    for vector in (block, block[::-1]):
        for start in range(K - len(vector) + 1):
            placed = (0,) * start + vector + (0,) * (K - len(vector) - start)
            check_dual(placed)
            yield placed


def score(w, u):
    mass = sum(x for x in w if x > 0)
    return abs(sum(x * u[i % N] for i, x in enumerate(w))) / mass


def audit(data):
    require(data["k_excl"] == K and data["UB"] == [1, 63], "unexpected setup")
    matrix = operator_matrix()
    words = [m for m in product((-1, 0, 1), repeat=N) if sum(m) == 0 and any(m)]
    require(len(words) == 50, "incomplete phase enumeration")
    require(not any(solve(matrix, (0,) * N)), "zero input did not vanish")
    solutions = {m: solve(matrix, m) for m in words}
    duals = data["peel_p5_duals"]
    require(len(duals) == 5, "expected five stored certificates")
    fixed, placed, represented = set(), set(), set()
    for item in duals:
        m, w = tuple(item["m"]), tuple(item["w"])
        require(all(type(x) is int for x in m) and m in solutions, "invalid mask")
        check_dual(w)
        require(score(w, solutions[m]) == F(*item["bound"]) > LIMIT,
                "incorrect stored dual bound")
        # A count of orbits alone cannot establish coverage on a finite row.
        for j in range(N):
            rotation = m[j:] + m[:j]
            represented.update((rotation, tuple(-v for v in rotation)))
        fixed.add(w)
        placed.update(placements(w))
    require(represented == set(words), "stored masks omit an orbit")
    require(fixed <= placed, "original placements lost")

    def worst(pool):
        return min(max(score(w, u) for w in pool) for u in solutions.values())

    raw = worst(fixed)
    expanded = worst(placed)
    require(raw > LIMIT, "a fixed-window phase failed the 1/63 test")
    require(expanded == F(1, 25) > LIMIT, "unexpected translated dual minimum")
    return {
        "window": K,
        "nonzero_masks": len(words),
        "stored_certificates": len(duals),
        "distinct_fixed_duals": len(fixed),
        "distinct_placed_duals": len(placed),
        "minimum_fixed": str(raw),
        "minimum_placed": str(expanded),
        "excluded_at_width": str(LIMIT),
    }


def controls(data):
    broken = deepcopy(data)
    broken["peel_p5_duals"][0]["w"][0] += 1
    missing = deepcopy(data)
    missing["peel_p5_duals"][0] = deepcopy(missing["peel_p5_duals"][1])
    rejected = []
    for candidate, reason in ((broken, "moment 0 is nonzero"),
                              (missing, "stored masks omit an orbit")):
        try:
            audit(candidate)
        except ValueError as error:
            if str(error) != reason:
                raise
            rejected.append(reason)
        else:
            raise ValueError(f"negative control accepted: {reason}")
    return rejected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", nargs="?", type=Path, default=Path("witness_wave4_spectral.json"))
    args = parser.parse_args()
    payload = args.witness.read_bytes()
    section = json.loads(payload)["octic_shifted_p3"]
    report = audit(section)
    report["negative_controls_rejected"] = controls(section)
    report["witness_sha256"] = sha256(payload).hexdigest()
    print(json.dumps(report, indent=2, sort_keys=True))
