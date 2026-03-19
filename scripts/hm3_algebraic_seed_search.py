#!/usr/bin/env python3
"""Search finite magma-term seeds for HM(3) equation chains.

We look for a finite magma (A, *) and ternary term operations m1,m2,m3
built from *, x, y, z such that:

  m1(x,y,y) = x
  m1(x,x,y) = m2(x,y,y)
  m2(x,x,y) = m3(x,y,y)
  m3(x,x,y) = y

for all x,y in A.

This is an algebraic-seed search: it does not construct a lambda model.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations, product
import argparse
import json
from typing import Dict, Iterable, List, Sequence, Tuple


Matrix = Tuple[Tuple[int, ...], ...]
Tensor3 = Tuple[Tuple[Tuple[int, ...], ...], ...]


@dataclass(frozen=True)
class Term:
    kind: str
    left: "Term | None" = None
    right: "Term | None" = None
    name: str = ""

    def pretty(self) -> str:
        if self.kind == "var":
            return self.name
        return f"({self.left.pretty()} * {self.right.pretty()})"


def var(name: str) -> Term:
    return Term(kind="var", name=name)


def node(left: Term, right: Term) -> Term:
    return Term(kind="op", left=left, right=right)


VARS = (var("x"), var("y"), var("z"))


def all_binary_tables(n: int) -> Iterable[Tuple[Tuple[int, ...], ...]]:
    total = n * n
    for flat in product(range(n), repeat=total):
        rows = tuple(tuple(flat[i * n : (i + 1) * n]) for i in range(n))
        yield rows


def eval_term(term: Term, table: Tuple[Tuple[int, ...], ...], x: int, y: int, z: int) -> int:
    if term.kind == "var":
        if term.name == "x":
            return x
        if term.name == "y":
            return y
        return z
    a = eval_term(term.left, table, x, y, z)
    b = eval_term(term.right, table, x, y, z)
    return table[a][b]


def term_tensor(term: Term, table: Tuple[Tuple[int, ...], ...], n: int) -> Tensor3:
    return tuple(
        tuple(
            tuple(eval_term(term, table, x, y, z) for z in range(n))
            for y in range(n)
        )
        for x in range(n)
    )


def head_matrix(tensor: Tensor3, n: int) -> Matrix:
    # H[x][y] = m(x,y,y)
    return tuple(tuple(tensor[x][y][y] for y in range(n)) for x in range(n))


def diag_matrix(tensor: Tensor3, n: int) -> Matrix:
    # D[x][y] = m(x,x,y)
    return tuple(tuple(tensor[x][x][y] for y in range(n)) for x in range(n))


def proj_x(n: int) -> Matrix:
    return tuple(tuple(x for _y in range(n)) for x in range(n))


def proj_y(n: int) -> Matrix:
    return tuple(tuple(y for y in range(n)) for _x in range(n))


def generate_terms(max_depth: int) -> List[Term]:
    by_depth: List[List[Term]] = [[] for _ in range(max_depth + 1)]
    by_depth[0] = list(VARS)
    all_terms: List[Term] = list(VARS)
    for d in range(1, max_depth + 1):
        level: List[Term] = []
        # Terms with max depth exactly d.
        for dl in range(d):
            for dr in range(d):
                if max(dl, dr) != d - 1:
                    continue
                for l in by_depth[dl]:
                    for r in by_depth[dr]:
                        level.append(node(l, r))
        by_depth[d] = level
        all_terms.extend(level)
    return all_terms


def dedup_terms_by_tensor(terms: Sequence[Term], table: Tuple[Tuple[int, ...], ...], n: int) -> List[Tuple[Term, Tensor3]]:
    seen: Dict[Tensor3, Term] = {}
    out: List[Tuple[Term, Tensor3]] = []
    for t in terms:
        tensor = term_tensor(t, table, n)
        if tensor in seen:
            continue
        seen[tensor] = t
        out.append((t, tensor))
    return out


def search_one_magma(
    table: Tuple[Tuple[int, ...], ...],
    n: int,
    terms: Sequence[Term],
    max_results: int,
) -> List[Tuple[Term, Term, Term]]:
    dedup = dedup_terms_by_tensor(terms, table, n)
    target_h = proj_x(n)
    target_d = proj_y(n)

    c1: List[Tuple[Term, Matrix, Matrix]] = []
    c3: List[Tuple[Term, Matrix, Matrix]] = []
    mids: List[Tuple[Term, Matrix, Matrix]] = []

    for term, tensor in dedup:
        h = head_matrix(tensor, n)
        d = diag_matrix(tensor, n)
        mids.append((term, h, d))
        if h == target_h:
            c1.append((term, h, d))
        if d == target_d:
            c3.append((term, h, d))

    # relation1: diag(m1) = head(m2)
    c1_by_diag: Dict[Matrix, List[Term]] = {}
    for t1, _h1, d1 in c1:
        c1_by_diag.setdefault(d1, []).append(t1)

    # relation2: diag(m2) = head(m3), with m3 in C3
    c3_by_head: Dict[Matrix, List[Term]] = {}
    for t3, h3, _d3 in c3:
        c3_by_head.setdefault(h3, []).append(t3)

    out: List[Tuple[Term, Term, Term]] = []
    for t2, h2, d2 in mids:
        lefts = c1_by_diag.get(h2, [])
        rights = c3_by_head.get(d2, [])
        if not lefts or not rights:
            continue
        for t1 in lefts:
            for t3 in rights:
                out.append((t1, t2, t3))
                if len(out) >= max_results:
                    return out
    return out


def format_table(table: Tuple[Tuple[int, ...], ...]) -> str:
    return "[" + ", ".join(str(list(r)) for r in table) + "]"


def table_to_list(table: Tuple[Tuple[int, ...], ...]) -> List[List[int]]:
    return [list(row) for row in table]


def encode_term(term: Term) -> Dict[str, object]:
    if term.kind == "var":
        return {"kind": "var", "name": term.name}
    return {
        "kind": "op",
        "left": encode_term(term.left),
        "right": encode_term(term.right),
    }


def witness_canonical_key(table: Matrix, t1: Tensor3, t2: Tensor3, t3: Tensor3) -> Tuple[Matrix, Tensor3, Tensor3, Tensor3]:
    n = len(table)
    best: Tuple[Matrix, Tensor3, Tensor3, Tensor3] | None = None
    for p in permutations(range(n)):
        table_m = tuple(
            tuple(p[table[p[i]][p[j]]] for j in range(n))
            for i in range(n)
        )
        t1_m = tuple(
            tuple(
                tuple(p[t1[p[i]][p[j]][p[k]]] for k in range(n))
                for j in range(n)
            )
            for i in range(n)
        )
        t2_m = tuple(
            tuple(
                tuple(p[t2[p[i]][p[j]][p[k]]] for k in range(n))
                for j in range(n)
            )
            for i in range(n)
        )
        t3_m = tuple(
            tuple(
                tuple(p[t3[p[i]][p[j]][p[k]]] for k in range(n))
                for j in range(n)
            )
            for i in range(n)
        )
        key = (table_m, t1_m, t2_m, t3_m)
        if best is None or key < best:
            best = key
    return best if best is not None else (table, t1, t2, t3)


def main() -> None:
    parser = argparse.ArgumentParser(description="Search HM(3) algebraic seeds in finite magmas")
    parser.add_argument(
        "--carrier-size",
        "--size",
        dest="carrier_size",
        type=int,
        default=2,
        help="Carrier cardinality |A| (not equation-set order)",
    )
    parser.add_argument("--max-depth", type=int, default=2, help="Max term depth")
    parser.add_argument("--max-magmas", type=int, default=0, help="Cap magma enumeration (0 = all)")
    parser.add_argument("--max-results", type=int, default=20, help="Max witness triples to print")
    parser.add_argument(
        "--iso-dedup",
        action="store_true",
        help="Deduplicate witnesses up to carrier renaming (isomorphism)",
    )
    parser.add_argument(
        "--json-out",
        type=str,
        default="",
        help="Optional path to write witness certificates as JSON",
    )
    args = parser.parse_args()

    n = args.carrier_size
    if n < 2:
        raise SystemExit("Use carrier-size >= 2 for nontrivial algebra seeds.")

    terms = generate_terms(args.max_depth)
    print(
        "HM(3) seed search: "
        f"carrier_size={n}, hm_order=3, max_depth={args.max_depth}, raw_terms={len(terms)}"
    )

    hits = 0
    scanned = 0
    certs: List[Dict[str, object]] = []
    iso_seen: set[Tuple[Matrix, Tensor3, Tensor3, Tensor3]] = set()
    skipped_iso = 0
    for table in all_binary_tables(n):
        if args.max_magmas and scanned >= args.max_magmas:
            break
        scanned += 1
        triples = search_one_magma(table, n, terms, max_results=max(1, args.max_results - hits))
        if not triples:
            continue

        print(f"\nMagma #{scanned} table={format_table(table)}")
        for t1, t2, t3 in triples:
            if args.iso_dedup:
                t1_tensor = term_tensor(t1, table, n)
                t2_tensor = term_tensor(t2, table, n)
                t3_tensor = term_tensor(t3, table, n)
                key = witness_canonical_key(table, t1_tensor, t2_tensor, t3_tensor)
                if key in iso_seen:
                    skipped_iso += 1
                    continue
                iso_seen.add(key)
            hits += 1
            print(f"  witness #{hits}")
            print(f"    m1(x,y,z) := {t1.pretty()}")
            print(f"    m2(x,y,z) := {t2.pretty()}")
            print(f"    m3(x,y,z) := {t3.pretty()}")
            certs.append(
                {
                    "carrier_size": n,
                    "hm_order": 3,
                    "magma_index": scanned,
                    "table": table_to_list(table),
                    "m1": {"pretty": t1.pretty(), "ast": encode_term(t1)},
                    "m2": {"pretty": t2.pretty(), "ast": encode_term(t2)},
                    "m3": {"pretty": t3.pretty(), "ast": encode_term(t3)},
                }
            )
            if hits >= args.max_results:
                break
        if hits >= args.max_results:
            break

    print(f"\nScanned magmas: {scanned}")
    print(f"Witness triples found: {hits}")
    if args.iso_dedup:
        print(f"Isomorphic duplicates skipped: {skipped_iso}")

    if args.json_out:
        payload = {
            "carrier_size": n,
            "hm_order": 3,
            "max_depth": args.max_depth,
            "max_magmas": args.max_magmas,
            "max_results": args.max_results,
            "scanned_magmas": scanned,
            "witness_count": hits,
            "witnesses": certs,
        }
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2)
        print(f"Certificate JSON written to: {args.json_out}")


if __name__ == "__main__":
    main()
