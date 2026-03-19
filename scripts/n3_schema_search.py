#!/usr/bin/env python3
"""Bounded schema search for n=3 witness templates.

This does not enumerate raw lambda terms. It enumerates small witness schemas with
holes, unfolds them once in the style used in the Coq proof, and scores how well
adjacent stages align with Eq_head / Eq_step / Eq_last trigger shapes.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from typing import Iterable, List, Sequence, Tuple


@dataclass(frozen=True)
class MApp:
    i: int
    a: str
    b: str
    c: str

    def __str__(self) -> str:
        return f"M{i_bracket(self.i)}({self.a},{self.b},{self.c})"


def i_bracket(i: int) -> str:
    return f"[{i}]"


@dataclass(frozen=True)
class PairSchema:
    left: MApp
    right: MApp

    def __str__(self) -> str:
        return f"f({self.left}, {self.right})"


@dataclass(frozen=True)
class Candidate:
    a_schema: PairSchema
    b_schema: PairSchema
    c_schema: PairSchema


def target_a_to_b() -> PairSchema:
    # Eq_step at i=1: M1(A,A,B) -> M2(A,B,B)
    return PairSchema(MApp(1, "A", "A", "B"), MApp(1, "A", "A", "B"))


def target_b_to_c(var: str = "t") -> PairSchema:
    # Eq_step at i=2: M2(A,A,t) -> M3(A,t,t)
    return PairSchema(MApp(2, "A", "A", var), MApp(2, "A", "A", var))


def target_c_close(var: str = "t") -> PairSchema:
    # Eq_last at n=3: M3(A,A,t) -> t
    return PairSchema(MApp(3, "A", "A", var), MApp(3, "A", "A", var))


def eq_mapp(x: MApp, y: MApp) -> bool:
    return x.i == y.i and x.a == y.a and x.b == y.b and x.c == y.c


def score_pair(actual: PairSchema, target: PairSchema) -> int:
    score = 0
    score += 5 if eq_mapp(actual.left, target.left) else 0
    score += 5 if eq_mapp(actual.right, target.right) else 0
    score += 2 if actual.left.i == target.left.i else 0
    score += 2 if actual.right.i == target.right.i else 0
    score += 1 if actual.left.a == target.left.a else 0
    score += 1 if actual.right.a == target.right.a else 0
    score += 1 if actual.left.b == target.left.b else 0
    score += 1 if actual.right.b == target.right.b else 0
    score += 1 if actual.left.c == target.left.c else 0
    score += 1 if actual.right.c == target.right.c else 0
    return score


def unfold_a_once(schema: PairSchema, a_symbol: str = "A") -> PairSchema:
    # Coarse unfolding model: x := A in M1(x,*,*) positions.
    l = MApp(schema.left.i, a_symbol if schema.left.a == "x" else schema.left.a, schema.left.b, schema.left.c)
    r = MApp(schema.right.i, a_symbol if schema.right.a == "x" else schema.right.a, schema.right.b, schema.right.c)
    return PairSchema(l, r)


def unfold_b_once(schema: PairSchema) -> PairSchema:
    # B is already expressed at A/B level in this bounded model.
    return schema


def unfold_c_once(schema: PairSchema) -> PairSchema:
    return schema


def generate_stage_schemas(stage_i: int, first_arg: Sequence[str], second_arg: Sequence[str], third_arg: Sequence[str]) -> Iterable[PairSchema]:
    for b1, c1, b2, c2 in product(second_arg, third_arg, second_arg, third_arg):
        left = MApp(stage_i, first_arg[0], b1, c1)
        right = MApp(stage_i, first_arg[0], b2, c2)
        yield PairSchema(left, right)


def generate_candidates() -> Iterable[Candidate]:
    # Keep search bounded and structured around proof-relevant shapes.
    a_schemas = list(generate_stage_schemas(1, ["x"], ["A", "B", "C"], ["A", "B", "C"]))
    b_schemas = list(generate_stage_schemas(2, ["A"], ["A", "B", "C"], ["A", "B", "C"]))
    c_schemas = list(generate_stage_schemas(3, ["A"], ["A", "B", "C"], ["A", "B", "C"]))

    for a, b, c in product(a_schemas, b_schemas, c_schemas):
        yield Candidate(a, b, c)


def score_candidate(cand: Candidate) -> Tuple[int, int, int, int]:
    a1 = unfold_a_once(cand.a_schema)
    b1 = unfold_b_once(cand.b_schema)
    c1 = unfold_c_once(cand.c_schema)

    s_ab = score_pair(a1, target_a_to_b())
    s_bc = score_pair(b1, target_b_to_c("B"))
    s_cc = score_pair(c1, target_c_close("B"))

    symmetry_bonus = 2 if eq_mapp(cand.a_schema.left, cand.a_schema.right) else 0
    total = s_ab + s_bc + s_cc + symmetry_bonus
    return total, s_ab, s_bc, s_cc


def top_candidates(limit: int = 15) -> List[Tuple[Tuple[int, int, int, int], Candidate]]:
    ranked: List[Tuple[Tuple[int, int, int, int], Candidate]] = []
    for cand in generate_candidates():
        ranked.append((score_candidate(cand), cand))

    ranked.sort(key=lambda x: x[0], reverse=True)
    return ranked[:limit]


def emit_rocq_skeleton(cand: Candidate) -> str:
    return (
        "(* Candidate witness skeleton *)\n"
        f"pose (A := (μ x, {cand.a_schema})).\n"
        f"pose (B := (μ y, μ z, {cand.b_schema})).\n"
        f"pose (C := (μ y, μ z, {cand.c_schema})).\n"
        "(* Try proving A = B, B = C, and use Eq_head/Eq_step/Eq_last bridges. *)"
    )


def main() -> None:
    print("n=3 schema search (bounded)")
    print("============================")
    for idx, (score, cand) in enumerate(top_candidates(), start=1):
        total, s_ab, s_bc, s_cc = score
        print(f"#{idx} score={total} [ab={s_ab}, bc={s_bc}, cc={s_cc}]")
        print(f"  A-body: {cand.a_schema}")
        print(f"  B-body: {cand.b_schema}")
        print(f"  C-body: {cand.c_schema}")
        print("  Rocq skeleton:")
        print("  " + emit_rocq_skeleton(cand).replace("\n", "\n  "))
        print()


if __name__ == "__main__":
    main()
