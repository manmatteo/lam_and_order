#!/usr/bin/env python3
"""Layer B feasibility probes on finite carriers.

This script checks whether finite-set semantics can satisfy two axioms from
lambdaterms.v:

1) mu_def interpreted as a global selector for ALL unary functions f: A -> A,
   i.e. every such f must have a fixed point.
2) mutual_fixpoint interpreted for ALL binary F,G: A^2 -> A,
   i.e. there must exist (a,b) with F(a,b)=a and G(a,b)=b.

For finite sets with |A| >= 2, (1) already fails by fixed-point-free maps.
This gives an immediate obstruction for finite countermodels in classical
set-theoretic semantics.
"""

from __future__ import annotations

from itertools import product
from typing import Iterable, List, Optional, Tuple


Unary = Tuple[int, ...]  # f(i) = Unary[i]
Binary = Tuple[int, ...]  # F(i,j) = Binary[i*n + j]


def all_unary(n: int) -> Iterable[Unary]:
    yield from product(range(n), repeat=n)


def all_binary(n: int) -> Iterable[Binary]:
    yield from product(range(n), repeat=n * n)


def unary_fixed_points(f: Unary) -> List[int]:
    return [i for i, v in enumerate(f) if i == v]


def has_joint_binary_fixpoint(F: Binary, G: Binary, n: int) -> bool:
    for a in range(n):
        for b in range(n):
            idx = a * n + b
            if F[idx] == a and G[idx] == b:
                return True
    return False


def find_mu_def_counterexample(n: int) -> Optional[Unary]:
    for f in all_unary(n):
        if not unary_fixed_points(f):
            return f
    return None


def find_mutual_fixpoint_counterexample(n: int) -> Optional[Tuple[Binary, Binary]]:
    # Exhaustive only feasible for n=2 in practice (16^2 pairs).
    if n != 2:
        return None
    binaries = list(all_binary(n))
    for F in binaries:
        for G in binaries:
            if not has_joint_binary_fixpoint(F, G, n):
                return (F, G)
    return None


def fmt_unary(f: Unary) -> str:
    return "[" + ", ".join(str(x) for x in f) + "]"


def fmt_binary(F: Binary, n: int) -> str:
    rows = []
    for i in range(n):
        row = F[i * n : (i + 1) * n]
        rows.append("[" + ", ".join(str(x) for x in row) + "]")
    return "[" + ", ".join(rows) + "]"


def main() -> None:
    for n in [1, 2, 3, 4]:
        print(f"\n=== carrier size n={n} ===")

        bad_unary = find_mu_def_counterexample(n)
        if bad_unary is None:
            print("mu_def feasibility (all unary maps have fixed points): YES")
        else:
            print("mu_def feasibility (all unary maps have fixed points): NO")
            print(f"  counterexample unary map f: {fmt_unary(bad_unary)}")
            print("  (no index i with f(i)=i)")

        bad_pair = find_mutual_fixpoint_counterexample(n)
        if bad_pair is None:
            if n == 2:
                print("mutual_fixpoint feasibility on all binary pairs: YES")
            else:
                print("mutual_fixpoint exhaustive check skipped (n!=2)")
        else:
            F, G = bad_pair
            print("mutual_fixpoint feasibility on all binary pairs: NO")
            print(f"  counterexample F table: {fmt_binary(F, n)}")
            print(f"  counterexample G table: {fmt_binary(G, n)}")
            print("  (no pair (a,b) with F(a,b)=a and G(a,b)=b)")


if __name__ == "__main__":
    main()
