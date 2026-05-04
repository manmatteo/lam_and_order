#!/usr/bin/env python3
"""
Search for n=3 witness schemas that preserve b/c coupling after the first bridge.

This script is deliberately different from the earlier schema search:

- it does not score candidates mainly by local bridge alignment,
- it scores them by what survives *after* the substitution A = B,
- it rejects candidates that collapse to isolated self-fixed-point equations.

The intended use is to find witness families worth sending to ATP, not to prove
the theorem directly.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import subprocess
from typing import Callable, Iterable

from nested_m_search import MApp, PairSchema, Sym, Term, Var, substitute_in_term


Y = Var("y")
Z = Var("z")
A = Sym("A")
B = Sym("B")
C = Sym("C")


@dataclass(frozen=True)
class Candidate:
    name: str
    g_schema: PairSchema
    h_schema: PairSchema


@dataclass(frozen=True)
class Analysis:
    name: str
    b_after_ab: str
    c_after_ab: str
    b_pair_is_diagonal: bool
    c_pair_is_diagonal: bool
    b_has_nested_cross_stage: bool
    c_has_nested_cross_stage: bool
    b_left_has_nested_cross_stage: bool
    b_right_has_nested_cross_stage: bool
    c_left_has_nested_cross_stage: bool
    c_right_has_nested_cross_stage: bool
    b_stage_variety: int
    c_stage_variety: int
    b_left_has_both_stages: bool
    b_right_has_both_stages: bool
    c_left_has_both_stages: bool
    c_right_has_both_stages: bool
    pair_separable: bool
    b_mentions_c: bool
    c_mentions_b: bool
    b_is_pure_self_fixed: bool
    c_is_pure_self_fixed: bool
    shared_symbol_count: int
    coupling_score: int
    b_size: int
    c_size: int
    b_depth: int
    c_depth: int
    b_free_var_count: int
    c_free_var_count: int
    export_rank: int
    strong_accept: bool
    exportable: bool
    accepted: bool


@dataclass(frozen=True)
class SearchConfig:
    term_limit: int
    max_term_depth: int
    max_term_size: int
    pair_limit: int
    export_count: int
    hard_export_count: int
    ultra_export_count: int
    run_vampire: bool
    vampire_time_limit: int
    vampire_mode: str
    run_leo3: bool
    leo3_time_limit: int
    leo3_extra_args: str


def substitute_ab(term: Term) -> Term:
    return substitute_in_term(term, {"A": B})


def normalize(term: Term) -> Term:
    """Apply the n=3 axioms recursively until a fixed point is reached."""

    current = term
    while True:
        next_term = normalize_once(current)
        if next_term == current:
            return current
        current = next_term


def normalize_once(term: Term) -> Term:
    if isinstance(term, MApp):
        arg1 = normalize_once(term.arg1)
        arg2 = normalize_once(term.arg2)
        arg3 = normalize_once(term.arg3)
        rebuilt = MApp(term.i, arg1, arg2, arg3)

        # Eq_head: M[1](x,y,y) = x
        if rebuilt.i == 1 and rebuilt.arg2 == rebuilt.arg3:
            return rebuilt.arg1

        # Eq_step_1: M[1](x,x,y) = M[2](x,y,y)
        if rebuilt.i == 1 and rebuilt.arg1 == rebuilt.arg2:
            return MApp(2, rebuilt.arg1, rebuilt.arg3, rebuilt.arg3)

        # Eq_step_2: M[2](x,x,y) = M[3](x,y,y)
        if rebuilt.i == 2 and rebuilt.arg1 == rebuilt.arg2:
            return MApp(3, rebuilt.arg1, rebuilt.arg3, rebuilt.arg3)

        # Eq_last: M[3](x,x,y) = y
        if rebuilt.i == 3 and rebuilt.arg1 == rebuilt.arg2:
            return rebuilt.arg3

        return rebuilt

    return term


def collect_symbols(term: Term) -> set[str]:
    if isinstance(term, Sym):
        return {term.name}
    if isinstance(term, Var):
        return set()
    if isinstance(term, MApp):
        return (
            collect_symbols(term.arg1)
            | collect_symbols(term.arg2)
            | collect_symbols(term.arg3)
        )
    return set()


def collect_free_vars(term: Term) -> set[str]:
    if isinstance(term, Var):
        return {term.name}
    if isinstance(term, Sym):
        return set()
    if isinstance(term, MApp):
        return (
            collect_free_vars(term.arg1)
            | collect_free_vars(term.arg2)
            | collect_free_vars(term.arg3)
        )
    return set()


def term_size(term: Term) -> int:
    if isinstance(term, (Var, Sym)):
        return 1
    if isinstance(term, MApp):
        return 1 + term_size(term.arg1) + term_size(term.arg2) + term_size(term.arg3)
    return 1


def term_depth(term: Term) -> int:
    if isinstance(term, (Var, Sym)):
        return 1
    if isinstance(term, MApp):
        return 1 + max(term_depth(term.arg1), term_depth(term.arg2), term_depth(term.arg3))
    return 1


def term_to_tptp(term: Term) -> str:
    if isinstance(term, Sym):
        return term.name.lower()
    if isinstance(term, Var):
        return f"u_{term.name.lower()}"
    if isinstance(term, MApp):
        return f"m{term.i}({term_to_tptp(term.arg1)},{term_to_tptp(term.arg2)},{term_to_tptp(term.arg3)})"
    raise TypeError(f"Unsupported term: {term!r}")


def term_to_thf(term: Term) -> str:
    if isinstance(term, Sym):
        return term.name.lower()
    if isinstance(term, Var):
        return term.name.upper()
    if isinstance(term, MApp):
        return f"(m{term.i} @ {term_to_thf(term.arg1)} @ {term_to_thf(term.arg2)} @ {term_to_thf(term.arg3)})"
    raise TypeError(f"Unsupported term: {term!r}")


def root_stage(term: Term) -> int | None:
    if isinstance(term, MApp):
        return term.i
    return None


def mentions_symbol(term: Term, name: str) -> bool:
    return name in collect_symbols(term)


def is_diagonal_pair(pair: PairSchema) -> bool:
    return pair.left == pair.right


def pair_symbols(pair: PairSchema) -> set[str]:
    return collect_symbols(pair.left) | collect_symbols(pair.right)


def pair_free_vars(pair: PairSchema) -> set[str]:
    return collect_free_vars(pair.left) | collect_free_vars(pair.right)


def pair_size(pair: PairSchema) -> int:
    return term_size(pair.left) + term_size(pair.right)


def pair_depth(pair: PairSchema) -> int:
    return max(term_depth(pair.left), term_depth(pair.right))


def stage_set(term: Term) -> set[int]:
    if isinstance(term, MApp):
        return {term.i} | stage_set(term.arg1) | stage_set(term.arg2) | stage_set(term.arg3)
    return set()


def has_nested_cross_stage(term: Term, parent_stage: int | None = None) -> bool:
    if not isinstance(term, MApp):
        return False
    if parent_stage is not None and term.i != parent_stage:
        return True
    return (
        has_nested_cross_stage(term.arg1, term.i)
        or has_nested_cross_stage(term.arg2, term.i)
        or has_nested_cross_stage(term.arg3, term.i)
    )


def term_has_both_stages(term: Term) -> bool:
    return {2, 3} <= stage_set(term)


def pair_is_separable(pair: PairSchema) -> bool:
    left_stages = stage_set(pair.left)
    right_stages = stage_set(pair.right)
    return left_stages.isdisjoint(right_stages) or pair_symbols(PairSchema(pair.left, pair.left)) != pair_symbols(PairSchema(pair.right, pair.right))


def is_pure_self_fixed(pair: PairSchema, self_symbol: str) -> bool:
    """
    Heuristic rejection criterion.

    Reject terms that already look like the old trap: a diagonal f(t,t) where
    the inner term mentions only the owning symbol and no cross-symbol.
    """

    if not is_diagonal_pair(pair):
        return False

    symbols = collect_symbols(pair.left)
    if not symbols:
        return False

    return symbols <= {self_symbol}


def score_candidate(candidate: Candidate) -> Analysis:
    g_after_ab = PairSchema(
        normalize(substitute_ab(candidate.g_schema.left)),
        normalize(substitute_ab(candidate.g_schema.right)),
    )
    h_after_ab = PairSchema(
        normalize(substitute_ab(candidate.h_schema.left)),
        normalize(substitute_ab(candidate.h_schema.right)),
    )

    b_pair_diagonal = is_diagonal_pair(g_after_ab)
    c_pair_diagonal = is_diagonal_pair(h_after_ab)
    b_left_nested_cross = has_nested_cross_stage(g_after_ab.left)
    b_right_nested_cross = has_nested_cross_stage(g_after_ab.right)
    c_left_nested_cross = has_nested_cross_stage(h_after_ab.left)
    c_right_nested_cross = has_nested_cross_stage(h_after_ab.right)
    b_left_has_both_stages = term_has_both_stages(g_after_ab.left)
    b_right_has_both_stages = term_has_both_stages(g_after_ab.right)
    c_left_has_both_stages = term_has_both_stages(h_after_ab.left)
    c_right_has_both_stages = term_has_both_stages(h_after_ab.right)
    b_nested_cross = b_left_nested_cross or b_right_nested_cross
    c_nested_cross = c_left_nested_cross or c_right_nested_cross
    b_mentions_c = mentions_symbol(g_after_ab.left, "C") or mentions_symbol(g_after_ab.right, "C")
    c_mentions_b = mentions_symbol(h_after_ab.left, "B") or mentions_symbol(h_after_ab.right, "B")
    b_self_fixed = is_pure_self_fixed(g_after_ab, "B")
    c_self_fixed = is_pure_self_fixed(h_after_ab, "C")
    b_stage_variety = len(stage_set(g_after_ab.left) | stage_set(g_after_ab.right))
    c_stage_variety = len(stage_set(h_after_ab.left) | stage_set(h_after_ab.right))
    pair_separable = pair_is_separable(g_after_ab) or pair_is_separable(h_after_ab)

    shared_symbols = pair_symbols(g_after_ab) & pair_symbols(h_after_ab)

    coupling_score = 0
    if b_mentions_c:
        coupling_score += 4
    if c_mentions_b:
        coupling_score += 4
    coupling_score += len(shared_symbols)
    if not b_self_fixed:
        coupling_score += 1
    if not c_self_fixed:
        coupling_score += 1
    if not b_pair_diagonal:
        coupling_score += 3
    if not c_pair_diagonal:
        coupling_score += 3
    if b_nested_cross:
        coupling_score += 5
    if c_nested_cross:
        coupling_score += 5
    if b_left_has_both_stages and b_right_has_both_stages:
        coupling_score += 4
    if c_left_has_both_stages and c_right_has_both_stages:
        coupling_score += 4
    coupling_score += b_stage_variety + c_stage_variety
    if not pair_separable:
        coupling_score += 6

    b_symbols = pair_symbols(g_after_ab)
    c_symbols = pair_symbols(h_after_ab)
    b_free_vars = pair_free_vars(g_after_ab)
    c_free_vars = pair_free_vars(h_after_ab)
    b_size = pair_size(g_after_ab)
    c_size = pair_size(h_after_ab)
    b_depth = pair_depth(g_after_ab)
    c_depth = pair_depth(h_after_ab)

    export_rank = coupling_score
    export_rank -= 2 * (b_size + c_size)
    export_rank -= 3 * (len(b_free_vars) + len(c_free_vars))
    export_rank -= 2 * (b_depth + c_depth)
    if b_pair_diagonal:
        export_rank -= 10
    if c_pair_diagonal:
        export_rank -= 10
    if not b_nested_cross:
        export_rank -= 12
    if not c_nested_cross:
        export_rank -= 12
    if not (b_left_has_both_stages and b_right_has_both_stages):
        export_rank -= 8
    if not (c_left_has_both_stages and c_right_has_both_stages):
        export_rank -= 8
    if pair_separable:
        export_rank -= 15
    if str(g_after_ab) == str(h_after_ab):
        export_rank -= 20

    strong_accept = (
        b_mentions_c
        and c_mentions_b
        and {"B", "C"} <= b_symbols
        and {"B", "C"} <= c_symbols
        and not b_pair_diagonal
        and not c_pair_diagonal
        and b_nested_cross
        and c_nested_cross
        and b_left_nested_cross
        and b_right_nested_cross
        and c_left_nested_cross
        and c_right_nested_cross
        and b_stage_variety >= 2
        and c_stage_variety >= 2
        and not pair_separable
        and str(g_after_ab) != str(h_after_ab)
        and not b_self_fixed
        and not c_self_fixed
    )

    exportable = (
        strong_accept
        and max(b_size, c_size) <= 18
        and max(b_depth, c_depth) <= 5
        and (len(b_free_vars) + len(c_free_vars)) == 0
    )

    accepted = ((b_mentions_c or c_mentions_b) and not (b_self_fixed and c_self_fixed))

    return Analysis(
        name=candidate.name,
        b_after_ab=str(g_after_ab),
        c_after_ab=str(h_after_ab),
        b_pair_is_diagonal=b_pair_diagonal,
        c_pair_is_diagonal=c_pair_diagonal,
        b_has_nested_cross_stage=b_nested_cross,
        c_has_nested_cross_stage=c_nested_cross,
        b_left_has_nested_cross_stage=b_left_nested_cross,
        b_right_has_nested_cross_stage=b_right_nested_cross,
        c_left_has_nested_cross_stage=c_left_nested_cross,
        c_right_has_nested_cross_stage=c_right_nested_cross,
        b_stage_variety=b_stage_variety,
        c_stage_variety=c_stage_variety,
        b_left_has_both_stages=b_left_has_both_stages,
        b_right_has_both_stages=b_right_has_both_stages,
        c_left_has_both_stages=c_left_has_both_stages,
        c_right_has_both_stages=c_right_has_both_stages,
        pair_separable=pair_separable,
        b_mentions_c=b_mentions_c,
        c_mentions_b=c_mentions_b,
        b_is_pure_self_fixed=b_self_fixed,
        c_is_pure_self_fixed=c_self_fixed,
        shared_symbol_count=len(shared_symbols),
        coupling_score=coupling_score,
        b_size=b_size,
        c_size=c_size,
        b_depth=b_depth,
        c_depth=c_depth,
        b_free_var_count=len(b_free_vars),
        c_free_var_count=len(c_free_vars),
        export_rank=export_rank,
        strong_accept=strong_accept,
        exportable=exportable,
        accepted=accepted,
    )


def term_priority(term: Term) -> tuple[int, int, int, str]:
    symbols = collect_symbols(term)
    score = 0
    if {"B", "C"} <= symbols:
        score += 6
    if root_stage(term) == 2:
        score += 1
    if root_stage(term) == 3:
        score += 1
    return (-score, term_depth(term), term_size(term), str(term))


def build_closed_term_pool(config: SearchConfig) -> list[Term]:
    seeds: list[Term] = [B, C]
    all_terms: dict[str, Term] = {str(term): term for term in seeds}
    frontier: list[Term] = seeds[:]

    for _ in range(1, config.max_term_depth):
        next_frontier: dict[str, Term] = {}
        build_pool = list(all_terms.values())
        for stage, arg1, arg2, arg3 in product((2, 3), build_pool, build_pool, build_pool):
            term = normalize(MApp(stage, arg1, arg2, arg3))
            term_key = str(term)
            if term_key in all_terms or term_key in next_frontier:
                continue
            if collect_free_vars(term):
                continue
            if {"B", "C"} - collect_symbols(term):
                continue
            if term_depth(term) > config.max_term_depth:
                continue
            if term_size(term) > config.max_term_size:
                continue
            next_frontier[term_key] = term
        if not next_frontier:
            break
        ordered = sorted(next_frontier.values(), key=term_priority)
        for term in ordered[: config.term_limit * 4]:
            all_terms[str(term)] = term
        frontier = ordered[: config.term_limit * 4]
        if not frontier:
            break

    ordered_all = sorted(all_terms.values(), key=term_priority)
    return ordered_all[: config.term_limit]


def stage_term_pool(stage: int, closed_terms: list[Term], config: SearchConfig) -> list[Term]:
    stage_terms = [term for term in closed_terms if root_stage(term) == stage]
    if len(stage_terms) >= config.term_limit:
        return stage_terms[: config.term_limit]

    generated: dict[str, Term] = {str(term): term for term in stage_terms}
    for arg1, arg2, arg3 in product(closed_terms, repeat=3):
        term = normalize(MApp(stage, arg1, arg2, arg3))
        term_key = str(term)
        if term_key in generated:
            continue
        if collect_free_vars(term):
            continue
        if {"B", "C"} - collect_symbols(term):
            continue
        if term_depth(term) > config.max_term_depth:
            continue
        if term_size(term) > config.max_term_size:
            continue
        generated[term_key] = term

    ordered = sorted(generated.values(), key=term_priority)
    return ordered[: config.term_limit]


def pair_priority(pair: PairSchema) -> tuple[int, int, int, str]:
    score = 0
    if pair.left != pair.right:
        score += 4
    if root_stage(pair.left) != root_stage(pair.right):
        score += 2
    if pair_symbols(pair.left if False else pair):
        score += 0
    return (-score, pair_depth(pair), pair_size(pair), str(pair))


def build_pairs(stage_terms: list[Term], config: SearchConfig) -> list[PairSchema]:
    pairs = [PairSchema(left, right) for left, right in product(stage_terms, repeat=2) if left != right]
    ordered = sorted(
        pairs,
        key=lambda pair: (
            -int(has_nested_cross_stage(pair.left)),
            -int(has_nested_cross_stage(pair.right)),
            -(root_stage(pair.left) != root_stage(pair.right)),
            -pair_depth(pair),
            -pair_size(pair),
            str(pair),
        ),
    )
    return ordered[: config.pair_limit]


def export_bucket(item: Analysis) -> tuple[int, int, int, int]:
    return (
        min(item.b_size, 12),
        min(item.c_size, 12),
        min(item.b_depth, 5),
        min(item.c_depth, 5),
    )


def hard_bucket(item: Analysis) -> tuple[int, int, int, int, int, int]:
    return (
        min(item.b_size, 20),
        min(item.c_size, 20),
        min(item.b_depth, 6),
        min(item.c_depth, 6),
        item.b_stage_variety,
        item.c_stage_variety,
    )


def ultra_bucket(item: Analysis) -> tuple[int, int, int, int, int, int, int, int]:
    return (
        min(item.b_size, 20),
        min(item.c_size, 20),
        min(item.b_depth, 6),
        min(item.c_depth, 6),
        item.b_stage_variety,
        item.c_stage_variety,
        int(item.b_left_has_both_stages and item.b_right_has_both_stages),
        int(item.c_left_has_both_stages and item.c_right_has_both_stages),
    )


def is_ultra_hard(item: Analysis) -> bool:
    return (
        item.strong_accept
        and item.b_has_nested_cross_stage
        and item.c_has_nested_cross_stage
        and item.b_left_has_both_stages
        and item.b_right_has_both_stages
        and item.c_left_has_both_stages
        and item.c_right_has_both_stages
        and item.b_depth >= 3
        and item.c_depth >= 3
        and (item.b_free_var_count + item.c_free_var_count) == 0
        and not item.pair_separable
    )


def generate_candidates(config: SearchConfig) -> Iterable[Candidate]:
    closed_terms = build_closed_term_pool(config)
    stage_g_terms = stage_term_pool(2, closed_terms, config)
    stage_h_terms = stage_term_pool(3, closed_terms, config)
    g_pairs = build_pairs(stage_g_terms, config)
    h_pairs = build_pairs(stage_h_terms, config)

    for index, (g_pair, h_pair) in enumerate(product(g_pairs, h_pairs), start=1):
        yield Candidate(
            name=f"coupled_{index}",
            g_schema=g_pair,
            h_schema=h_pair,
        )


def export_tptp_benchmarks(
    analyses: list[Analysis],
    candidates: dict[str, Candidate],
    export_dir: Path,
    export_count: int,
    hard_only: bool = False,
    analyses_filter: Callable[[Analysis], bool] | None = None,
) -> list[str]:
    export_dir.mkdir(parents=True, exist_ok=True)

    for stale_file in export_dir.glob("*.p"):
        stale_file.unlink()

    exported_paths: list[str] = []
    seen_forms: set[tuple[str, str]] = set()
    seen_buckets: set[tuple[int, int, int, int]] = set()
    seen_hard_buckets: set[tuple[int, int, int, int, int, int]] = set()

    ordered = sorted(
        (
            item
            for item in analyses
            if item.exportable
            and (analyses_filter(item) if analyses_filter is not None else True)
            and (not hard_only or (item.strong_accept and item.b_has_nested_cross_stage and item.c_has_nested_cross_stage and item.b_depth >= 3 and item.c_depth >= 3 and not item.pair_separable))
        ),
        key=lambda item: (-item.export_rank, -(item.b_size + item.c_size), -(item.b_depth + item.c_depth), item.name),
    )

    def maybe_export(item: Analysis) -> bool:
        nonlocal exported_paths
        form_key = (item.b_after_ab, item.c_after_ab)
        if form_key in seen_forms:
            return False
        seen_forms.add(form_key)

        candidate = candidates[item.name]
        b_left = term_to_tptp(normalize(substitute_ab(candidate.g_schema.left)))
        b_right = term_to_tptp(normalize(substitute_ab(candidate.g_schema.right)))
        c_left = term_to_tptp(normalize(substitute_ab(candidate.h_schema.left)))
        c_right = term_to_tptp(normalize(substitute_ab(candidate.h_schema.right)))

        content = "\n".join([
            f"% Auto-generated from scripts/post_bridge_coupling_search.py: {item.name}",
            "% Post-bridge screening benchmark with A=B already substituted.",
            "",
            "include('atp/n3_core_axioms.p').",
            "",
            "fof(b_post_bridge, axiom,",
            f"    b = f({b_left},{b_right})).",
            "",
            "fof(c_post_bridge, axiom,",
            f"    c = f({c_left},{c_right})).",
            "",
            "fof(coupling_candidate_goal, conjecture,",
            "    b = c).",
            "",
        ])

        out_path = export_dir / f"{item.name}.p"
        out_path.write_text(content, encoding="ascii")
        exported_paths.append(str(out_path))
        return True

    for item in ordered:
        if len(exported_paths) >= export_count:
            break
        if hard_only:
            bucket = hard_bucket(item)
            if bucket in seen_hard_buckets:
                continue
            if maybe_export(item):
                seen_hard_buckets.add(bucket)
        else:
            bucket = export_bucket(item)
            if bucket in seen_buckets:
                continue
            if maybe_export(item):
                seen_buckets.add(bucket)

    for item in ordered:
        if len(exported_paths) >= export_count:
            break
        maybe_export(item)

    return exported_paths


def export_thf_benchmarks(
    analyses: list[Analysis],
    candidates: dict[str, Candidate],
    export_dir: Path,
    export_count: int,
) -> list[str]:
    export_dir.mkdir(parents=True, exist_ok=True)

    for stale_file in export_dir.glob("*.p"):
        stale_file.unlink()

    exported_paths: list[str] = []
    seen_forms: set[tuple[str, str]] = set()
    seen_buckets: set[tuple[int, int, int, int, int, int]] = set()

    ordered = sorted(
        (
            item
            for item in analyses
            if item.strong_accept
            and item.b_has_nested_cross_stage
            and item.c_has_nested_cross_stage
            and item.b_depth >= 3
            and item.c_depth >= 3
            and (item.b_free_var_count + item.c_free_var_count) == 0
            and not item.pair_separable
        ),
        key=lambda item: (-item.export_rank, -(item.b_size + item.c_size), -(item.b_depth + item.c_depth), item.name),
    )

    def maybe_export(item: Analysis) -> bool:
        nonlocal exported_paths
        form_key = (item.b_after_ab, item.c_after_ab)
        if form_key in seen_forms:
            return False
        seen_forms.add(form_key)

        candidate = candidates[item.name]
        b_left = term_to_thf(normalize(substitute_ab(candidate.g_schema.left)))
        b_right = term_to_thf(normalize(substitute_ab(candidate.g_schema.right)))
        c_left = term_to_thf(normalize(substitute_ab(candidate.h_schema.left)))
        c_right = term_to_thf(normalize(substitute_ab(candidate.h_schema.right)))

        content = "\n".join([
            f"% Auto-generated THF hard-frontier benchmark: {item.name}",
            "thf(obj_type, type, obj: $tType).",
            "thf(f_type, type, f: obj > obj > obj).",
            "thf(m1_type, type, m1: obj > obj > obj > obj).",
            "thf(m2_type, type, m2: obj > obj > obj > obj).",
            "thf(m3_type, type, m3: obj > obj > obj > obj).",
            "thf(b_type, type, b: obj).",
            "thf(c_type, type, c: obj).",
            "",
            "thf(eq_head, axiom, ! [X:obj, Y:obj] : ((m1 @ X @ Y @ Y) = X)).",
            "thf(eq_step_1, axiom, ! [X:obj, Y:obj] : ((m1 @ X @ X @ Y) = (m2 @ X @ Y @ Y))).",
            "thf(eq_step_2, axiom, ! [X:obj, Y:obj] : ((m2 @ X @ X @ Y) = (m3 @ X @ Y @ Y))).",
            "thf(eq_last, axiom, ! [X:obj, Y:obj] : ((m3 @ X @ X @ Y) = Y)).",
            "",
            "thf(b_post_bridge, axiom,",
            f"    b = (f @ {b_left} @ {b_right})).",
            "",
            "thf(c_post_bridge, axiom,",
            f"    c = (f @ {c_left} @ {c_right})).",
            "",
            "thf(coupling_candidate_goal, conjecture,",
            "    b = c).",
            "",
        ])

        out_path = export_dir / f"{item.name}.p"
        out_path.write_text(content, encoding="ascii")
        exported_paths.append(str(out_path))
        return True

    for item in ordered:
        if len(exported_paths) >= export_count:
            break
        bucket = hard_bucket(item)
        if bucket in seen_buckets:
            continue
        if maybe_export(item):
            seen_buckets.add(bucket)

    for item in ordered:
        if len(exported_paths) >= export_count:
            break
        maybe_export(item)

    return exported_paths


def thf_prelude() -> list[str]:
    return [
        "thf(obj_type, type, obj: $tType).",
        "thf(f_type, type, f: obj > obj > obj).",
        "thf(m1_type, type, m1: obj > obj > obj > obj).",
        "thf(m2_type, type, m2: obj > obj > obj > obj).",
        "thf(m3_type, type, m3: obj > obj > obj > obj).",
        "thf(b_type, type, b: obj).",
        "thf(c_type, type, c: obj).",
        "",
        "thf(eq_head, axiom, ! [X:obj, Y:obj] : ((m1 @ X @ Y @ Y) = X)).",
        "thf(eq_step_1, axiom, ! [X:obj, Y:obj] : ((m1 @ X @ X @ Y) = (m2 @ X @ Y @ Y))).",
        "thf(eq_step_2, axiom, ! [X:obj, Y:obj] : ((m2 @ X @ X @ Y) = (m3 @ X @ Y @ Y))).",
        "thf(eq_last, axiom, ! [X:obj, Y:obj] : ((m3 @ X @ X @ Y) = Y)).",
        "",
    ]


def export_factored_thf_benchmarks(
    analyses: list[Analysis],
    candidates: dict[str, Candidate],
    export_dir: Path,
    export_count: int,
) -> list[str]:
    export_dir.mkdir(parents=True, exist_ok=True)

    for stale_file in export_dir.glob("*.p"):
        stale_file.unlink()

    exported_paths: list[str] = []
    seen_forms: set[tuple[str, str]] = set()
    seen_buckets: set[tuple[int, int, int, int, int, int, int, int]] = set()

    ordered = sorted(
        (item for item in analyses if is_ultra_hard(item)),
        key=lambda item: (-item.export_rank, -(item.b_size + item.c_size), -(item.b_depth + item.c_depth), item.name),
    )

    for item in ordered:
        if len(seen_forms) >= export_count:
            break
        form_key = (item.b_after_ab, item.c_after_ab)
        if form_key in seen_forms:
            continue
        bucket = ultra_bucket(item)
        if bucket in seen_buckets:
            continue
        seen_forms.add(form_key)
        seen_buckets.add(bucket)

        candidate = candidates[item.name]
        b_left = term_to_thf(normalize(substitute_ab(candidate.g_schema.left)))
        b_right = term_to_thf(normalize(substitute_ab(candidate.g_schema.right)))
        c_left = term_to_thf(normalize(substitute_ab(candidate.h_schema.left)))
        c_right = term_to_thf(normalize(substitute_ab(candidate.h_schema.right)))

        shared_axioms = thf_prelude() + [
            "thf(b_post_bridge, axiom,",
            f"    b = (f @ {b_left} @ {b_right})).",
            "",
            "thf(c_post_bridge, axiom,",
            f"    c = (f @ {c_left} @ {c_right})).",
            "",
        ]

        left_content = "\n".join([
            f"% Factored THF left-component benchmark: {item.name}",
            *shared_axioms,
            "thf(left_component_goal, conjecture,",
            f"    {b_left} = {c_left}).",
            "",
        ])
        right_content = "\n".join([
            f"% Factored THF right-component benchmark: {item.name}",
            *shared_axioms,
            "thf(right_component_goal, conjecture,",
            f"    {b_right} = {c_right}).",
            "",
        ])
        combine_content = "\n".join([
            f"% Factored THF bridge-from-components benchmark: {item.name}",
            *thf_prelude(),
            "thf(b_post_bridge, axiom,",
            f"    b = (f @ {b_left} @ {b_right})).",
            "",
            "thf(c_post_bridge, axiom,",
            f"    c = (f @ {c_left} @ {c_right})).",
            "",
            "thf(left_component_axiom, axiom,",
            f"    {b_left} = {c_left}).",
            "",
            "thf(right_component_axiom, axiom,",
            f"    {b_right} = {c_right}).",
            "",
            "thf(bridge_from_components_goal, conjecture,",
            "    b = c).",
            "",
        ])

        left_path = export_dir / f"{item.name}_left.p"
        right_path = export_dir / f"{item.name}_right.p"
        combine_path = export_dir / f"{item.name}_bridge.p"
        left_path.write_text(left_content, encoding="ascii")
        right_path.write_text(right_content, encoding="ascii")
        combine_path.write_text(combine_content, encoding="ascii")
        exported_paths.extend([str(left_path), str(right_path), str(combine_path)])

    return exported_paths


def parse_szs_status(output: str) -> str:
    for line in output.splitlines():
        if "SZS status" in line:
            parts = line.strip().split()
            if len(parts) >= 4:
                return parts[3]
    return "Unknown"


def screen_with_vampire(paths: list[str], config: SearchConfig) -> list[tuple[str, str]]:
    results: list[tuple[str, str]] = []
    for path in paths:
        command = [
            "nix",
            "develop",
            "--impure",
            "-c",
            "vampire",
            "--mode",
            config.vampire_mode,
            "--time_limit",
            str(config.vampire_time_limit),
            path,
        ]
        try:
            completed = subprocess.run(
                command,
                capture_output=True,
                text=True,
                check=False,
                timeout=config.vampire_time_limit + 10,
            )
            status = parse_szs_status(completed.stdout)
        except subprocess.TimeoutExpired:
            status = "Timeout"
        results.append((path, status))
    return results


def screen_with_leo3(paths: list[str], config: SearchConfig) -> list[tuple[str, str]]:
    results: list[tuple[str, str]] = []
    extra_args = [arg for arg in config.leo3_extra_args.split() if arg]
    for path in paths:
        command = [
            "nix",
            "develop",
            "--impure",
            "-c",
            "leo3",
            path,
            "-t",
            str(config.leo3_time_limit),
        ] + extra_args
        try:
            completed = subprocess.run(
                command,
                capture_output=True,
                text=True,
                check=False,
                timeout=config.leo3_time_limit + 15,
            )
            status = parse_szs_status(completed.stdout)
        except subprocess.TimeoutExpired:
            status = "Timeout"
        results.append((path, status))
    return results


def parse_args() -> SearchConfig:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--term-limit", type=int, default=18)
    parser.add_argument("--max-term-depth", type=int, default=4)
    parser.add_argument("--max-term-size", type=int, default=10)
    parser.add_argument("--pair-limit", type=int, default=120)
    parser.add_argument("--export-count", type=int, default=24)
    parser.add_argument("--hard-export-count", type=int, default=16)
    parser.add_argument("--ultra-export-count", type=int, default=8)
    parser.add_argument("--run-vampire", action="store_true")
    parser.add_argument("--vampire-time-limit", type=int, default=10)
    parser.add_argument("--vampire-mode", default="casc")
    parser.add_argument("--run-leo3", action="store_true")
    parser.add_argument("--leo3-time-limit", type=int, default=20)
    parser.add_argument("--leo3-extra-args", default="")
    args = parser.parse_args()
    return SearchConfig(
        term_limit=args.term_limit,
        max_term_depth=args.max_term_depth,
        max_term_size=args.max_term_size,
        pair_limit=args.pair_limit,
        export_count=args.export_count,
        hard_export_count=args.hard_export_count,
        ultra_export_count=args.ultra_export_count,
        run_vampire=args.run_vampire,
        vampire_time_limit=args.vampire_time_limit,
        vampire_mode=args.vampire_mode,
        run_leo3=args.run_leo3,
        leo3_time_limit=args.leo3_time_limit,
        leo3_extra_args=args.leo3_extra_args,
    )


def main() -> None:
    config = parse_args()
    candidate_list = list(generate_candidates(config))
    candidate_map = {candidate.name: candidate for candidate in candidate_list}
    analyses = [score_candidate(candidate) for candidate in candidate_list]
    analyses.sort(
        key=lambda item: (
            -int(item.exportable),
            -int(item.strong_accept),
            -item.export_rank,
            -item.coupling_score,
            item.b_size + item.c_size,
            item.name,
        )
    )

    top = analyses[:20]
    accepted = [item for item in analyses if item.accepted]
    strong = [item for item in analyses if item.strong_accept]
    exportable = [item for item in analyses if item.exportable]

    print("=" * 80)
    print("POST-BRIDGE COUPLING SEARCH")
    print("=" * 80)
    print()
    print(
        "Config: "
        f"term_limit={config.term_limit}, "
        f"max_term_depth={config.max_term_depth}, "
        f"max_term_size={config.max_term_size}, "
        f"pair_limit={config.pair_limit}, "
        f"export_count={config.export_count}, "
        f"hard_export_count={config.hard_export_count}, "
        f"run_vampire={config.run_vampire}, "
        f"run_leo3={config.run_leo3}"
    )
    print()
    print(f"Total candidates: {len(analyses)}")
    print(f"Accepted by coupling filter: {len(accepted)}")
    print(f"Strongly accepted: {len(strong)}")
    print(f"Exportable frontier: {len(exportable)}")
    hard_frontier = [
        item
        for item in analyses
        if item.strong_accept
        and item.b_has_nested_cross_stage
        and item.c_has_nested_cross_stage
        and item.b_depth >= 3
        and item.c_depth >= 3
        and (item.b_free_var_count + item.c_free_var_count) == 0
        and not item.pair_separable
    ]
    print(f"Hard frontier: {len(hard_frontier)}")
    ultra_hard_frontier = [item for item in analyses if is_ultra_hard(item)]
    print(f"Ultra-hard frontier: {len(ultra_hard_frontier)}")
    print()

    for item in top:
        if item.strong_accept:
            status = "STRONG"
        elif item.accepted:
            status = "ACCEPT"
        else:
            status = "reject"
        if item.exportable:
            status = "EXPORT"
        print(f"{item.name}: {status}, coupling={item.coupling_score}, export={item.export_rank}")
        print(f"  B after A=B: {item.b_after_ab}")
        print(f"  C after A=B: {item.c_after_ab}")
        print(
            "  flags: "
            f"B diagonal={item.b_pair_is_diagonal}, "
            f"C diagonal={item.c_pair_is_diagonal}, "
            f"B nested-cross={item.b_has_nested_cross_stage}, "
            f"C nested-cross={item.c_has_nested_cross_stage}, "
            f"B stages={item.b_stage_variety}, "
            f"C stages={item.c_stage_variety}, "
            f"B both-stages=({item.b_left_has_both_stages},{item.b_right_has_both_stages}), "
            f"C both-stages=({item.c_left_has_both_stages},{item.c_right_has_both_stages}), "
            f"separable={item.pair_separable}, "
            f"B mentions C={item.b_mentions_c}, "
            f"C mentions B={item.c_mentions_b}, "
            f"B pure-self={item.b_is_pure_self_fixed}, "
            f"C pure-self={item.c_is_pure_self_fixed}, "
            f"shared={item.shared_symbol_count}, "
            f"size=({item.b_size},{item.c_size}), "
            f"depth=({item.b_depth},{item.c_depth}), "
            f"freevars=({item.b_free_var_count},{item.c_free_var_count})"
        )
        print()

    output = [analysis.__dict__ for analysis in analyses]
    with open("post_bridge_coupling_analysis.json", "w", encoding="utf-8") as handle:
        json.dump(output, handle, indent=2)

    print("Saved full results to post_bridge_coupling_analysis.json")

    exported_paths = export_tptp_benchmarks(
        analyses,
        candidate_map,
        Path("atp/generated_coupling"),
        export_count=config.export_count,
        hard_only=False,
    )
    print(f"Exported {len(exported_paths)} ATP benchmarks to atp/generated_coupling")
    for path in exported_paths[:8]:
        print(f"  {path}")

    hard_exported_paths = export_tptp_benchmarks(
        analyses,
        candidate_map,
        Path("atp/generated_coupling_hard"),
        export_count=config.hard_export_count,
        hard_only=True,
    )
    print(f"Exported {len(hard_exported_paths)} ATP benchmarks to atp/generated_coupling_hard")
    for path in hard_exported_paths[:8]:
        print(f"  {path}")

    hard_thf_paths = export_thf_benchmarks(
        analyses,
        candidate_map,
        Path("atp/generated_coupling_hard_thf"),
        export_count=config.hard_export_count,
    )
    print(f"Exported {len(hard_thf_paths)} THF benchmarks to atp/generated_coupling_hard_thf")
    for path in hard_thf_paths[:8]:
        print(f"  {path}")

    ultra_hard_paths = export_tptp_benchmarks(
        analyses,
        candidate_map,
        Path("atp/generated_coupling_ultra_hard"),
        export_count=config.ultra_export_count,
        hard_only=True,
        analyses_filter=is_ultra_hard,
    )
    print(f"Exported {len(ultra_hard_paths)} ATP benchmarks to atp/generated_coupling_ultra_hard")
    for path in ultra_hard_paths[:8]:
        print(f"  {path}")

    ultra_hard_thf_paths = export_thf_benchmarks(
        [item for item in analyses if is_ultra_hard(item)],
        candidate_map,
        Path("atp/generated_coupling_ultra_hard_thf"),
        export_count=config.ultra_export_count,
    )
    print(f"Exported {len(ultra_hard_thf_paths)} THF benchmarks to atp/generated_coupling_ultra_hard_thf")
    for path in ultra_hard_thf_paths[:8]:
        print(f"  {path}")

    factored_thf_paths = export_factored_thf_benchmarks(
        analyses,
        candidate_map,
        Path("atp/generated_coupling_ultra_hard_factored_thf"),
        export_count=config.ultra_export_count,
    )
    print(f"Exported {len(factored_thf_paths)} factored THF benchmarks to atp/generated_coupling_ultra_hard_factored_thf")
    for path in factored_thf_paths[:8]:
        print(f"  {path}")

    if config.run_vampire and exported_paths:
        print()
        print("Vampire screening:")
        for path, status in screen_with_vampire(exported_paths, config):
            print(f"  {path}: {status}")

    if config.run_vampire and hard_exported_paths:
        print()
        print("Vampire hard-frontier screening:")
        for path, status in screen_with_vampire(hard_exported_paths, config):
            print(f"  {path}: {status}")

    if config.run_leo3 and hard_thf_paths:
        print()
        print("Leo-III hard-frontier screening:")
        for path, status in screen_with_leo3(hard_thf_paths, config):
            print(f"  {path}: {status}")

    if config.run_leo3 and ultra_hard_thf_paths:
        print()
        print("Leo-III ultra-hard-frontier screening:")
        for path, status in screen_with_leo3(ultra_hard_thf_paths, config):
            print(f"  {path}: {status}")

    if config.run_leo3 and factored_thf_paths:
        print()
        print("Leo-III factored ultra-hard screening:")
        for path, status in screen_with_leo3(factored_thf_paths, config):
            print(f"  {path}: {status}")


if __name__ == "__main__":
    main()