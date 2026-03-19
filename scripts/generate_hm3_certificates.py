#!/usr/bin/env python3
"""Generate Rocq certificates from HM(3) JSON witness files."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any, Dict, List


def mk_carrier_constructors(n: int) -> List[str]:
    return [f"a{i}" for i in range(n)]


def render_term(ast: Dict[str, Any]) -> str:
    kind = ast["kind"]
    if kind == "var":
        name = ast["name"]
        if name not in ("x", "y", "z"):
            raise ValueError(f"Unknown variable name in AST: {name}")
        return name
    if kind == "op":
        left = render_term(ast["left"])
        right = render_term(ast["right"])
        return f"(op {left} {right})"
    raise ValueError(f"Unknown AST kind: {kind}")


def render_op_definition(table: List[List[int]]) -> str:
    n = len(table)
    cons = mk_carrier_constructors(n)
    lines: List[str] = []
    lines.append("Definition op (x y : A) : A :=")
    lines.append("  match x, y with")
    for i in range(n):
        for j in range(n):
            lines.append(f"  | {cons[i]}, {cons[j]} => {cons[table[i][j]]}")
    lines.append("  end.")
    return "\n".join(lines)


def render_certificate(module_name: str, witness: Dict[str, Any], witness_idx: int) -> str:
    n = int(witness["carrier_size"])
    hm_order = int(witness["hm_order"])
    if hm_order != 3:
        raise ValueError(f"Only HM(3) supported, got hm_order={hm_order}")

    cons = mk_carrier_constructors(n)
    table = witness["table"]
    m1_ast = witness["m1"]["ast"]
    m2_ast = witness["m2"]["ast"]
    m3_ast = witness["m3"]["ast"]

    m1 = render_term(m1_ast)
    m2 = render_term(m2_ast)
    m3 = render_term(m3_ast)

    op_def = render_op_definition(table)

    nontrivial_lemma = ""
    if n >= 2:
        nontrivial_lemma = (
            "\nLemma carrier_nontrivial : a0 <> a1.\n"
            "Proof.\n"
            "  discriminate.\n"
            "Qed.\n"
        )

    return f"""Require Import Coq.Init.Nat.

Module {module_name}.

(* Generated from HM(3) witness #{witness_idx}. *)
Inductive A : Type := {' | '.join(cons)}.

{op_def}

Definition m1 (x y z : A) : A := {m1}.
Definition m2 (x y z : A) : A := {m2}.
Definition m3 (x y z : A) : A := {m3}.

Lemma hm3_head : forall x y, m1 x y y = x.
Proof.
  intros x y.
  destruct x, y; reflexivity.
Qed.

Lemma hm3_step1 : forall x y, m1 x x y = m2 x y y.
Proof.
  intros x y.
  destruct x, y; reflexivity.
Qed.

Lemma hm3_step2 : forall x y, m2 x x y = m3 x y y.
Proof.
  intros x y.
  destruct x, y; reflexivity.
Qed.

Lemma hm3_last : forall x y, m3 x x y = y.
Proof.
  intros x y.
  destruct x, y; reflexivity.
Qed.
{nontrivial_lemma}
End {module_name}.
"""


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate Rocq HM(3) certificate files")
    parser.add_argument("--input", required=True, help="Input JSON witness file")
    parser.add_argument(
        "--out-dir",
        default="generated_certificates",
        help="Output directory for generated .v files",
    )
    parser.add_argument(
        "--prefix",
        default="hm3_witness",
        help="Filename/module prefix",
    )
    args = parser.parse_args()

    input_path = Path(args.input)
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    payload = json.loads(input_path.read_text(encoding="utf-8"))
    witnesses = payload.get("witnesses", [])
    if not isinstance(witnesses, list) or not witnesses:
        raise SystemExit("No witnesses found in input JSON.")

    generated: List[Path] = []
    for i, witness in enumerate(witnesses, start=1):
        module_name = f"{args.prefix}_{i}"
        file_name = f"{module_name}.v"
        content = render_certificate(module_name, witness, i)
        out_path = out_dir / file_name
        out_path.write_text(content, encoding="utf-8")
        generated.append(out_path)

    print(f"Generated {len(generated)} certificate file(s):")
    for p in generated:
        print(f"  {p}")


if __name__ == "__main__":
    main()
