#!/usr/bin/env python3
"""
Enhanced schema search for n=3 with nested M operators.

The original search constrained all M applications to operate on free variables {x,y,z}
or fixed symbols {A,B,C}. This new search explores schemas where M applications are
nested: e.g., F uses M_1(M_j(...),...) or similar structures.

Key hypothesis: Nesting creates structural barriers that prevent the collapse that
kills the rigid approach.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List, Tuple, Optional
from itertools import product
import json

@dataclass(frozen=True)
class Term:
    """Base term representation."""
    pass

@dataclass(frozen=True)
class Var(Term):
    """Free variable like x, y, z."""
    name: str
    def __str__(self) -> str:
        return self.name

@dataclass(frozen=True)
class Sym(Term):
    """Fixed symbol like A, B, C (used in mutual recursion context)."""
    name: str
    def __str__(self) -> str:
        return self.name

@dataclass(frozen=True)
class MApp(Term):
    """Application of M_i to three terms: M_i @ t1 @ t2 @ t3."""
    i: int
    arg1: Term
    arg2: Term
    arg3: Term
    
    def __str__(self) -> str:
        return f"M[{self.i}]({self.arg1},{self.arg2},{self.arg3})"

@dataclass(frozen=True)
class PairSchema:
    """A pair of terms used as arguments to f(left, right)."""
    left: Term
    right: Term
    
    def __str__(self) -> str:
        return f"f({self.left}, {self.right})"

@dataclass
class NestedCandidate:
    """
    A complete candidate schema for n=3 mutual fixpoint:
    - F_schema: used with M_1
    - G_schema: used with M_2  
    - H_schema: used with M_3
    
    Each schema specifies the structure around the fixed stages (A, B, C).
    """
    name: str
    f_schema: PairSchema  # For A = μ x. f_schema[x/x, A/A, B/B, C/C]
    g_schema: PairSchema  # For B = μ y. g_schema[y/y, A/A, B/B, C/C]
    h_schema: PairSchema  # For C = μ y,z. h_schema[y,z/free, A/A, B/B, C/C]
    
    # Structural metadata
    nesting_positions: List[Tuple[int, str, int]] = field(default_factory=list)
    # (stage_i, position_name, nested_m_index)
    
    def describe(self) -> str:
        """Human-readable description of the schema structure."""
        items = [f"Name: {self.name}"]
        items.append(f"F: {self.f_schema}")
        items.append(f"G: {self.g_schema}")
        items.append(f"H: {self.h_schema}")
        if self.nesting_positions:
            items.append(f"Nesting: {self.nesting_positions}")
        return "\n".join(items)

# ============================================================================
# Rigidly constrained schemas (for reference/comparison)
# ============================================================================

def rigid_schema_n3() -> NestedCandidate:
    """The original rigid schema that fails."""
    f_pair = PairSchema(
        MApp(1, Var("x"), Sym("A"), Sym("B")),
        MApp(1, Var("x"), Sym("A"), Sym("B"))
    )
    g_pair = PairSchema(
        MApp(2, Sym("A"), Sym("B"), Var("y")),
        MApp(2, Sym("A"), Sym("B"), Var("y"))
    )
    h_pair = PairSchema(
        MApp(3, Sym("A"), Sym("B"), Var("y")),
        MApp(3, Sym("A"), Sym("B"), Var("z"))
    )
    return NestedCandidate("rigid_baseline", f_pair, g_pair, h_pair)

# ============================================================================
# Nested M operator schemas
# ============================================================================

def nested_schema_1() -> NestedCandidate:
    """
    Nest M_2 in the first argument of M_1 at stage F.
    
    F: M_1 @ (M_2 @ x @ x @ B) @ A @ B
    G: M_2 @ A @ B @ y  (unchanged)
    H: M_3 @ A @ B @ y / z  (unchanged)
    
    Hypothesis: The nested M_2 @ x @ x @ B creates a structural barrier.
    """
    f_pair = PairSchema(
        MApp(1, MApp(2, Var("x"), Var("x"), Sym("B")), Sym("A"), Sym("B")),
        MApp(1, MApp(2, Var("x"), Var("x"), Sym("B")), Sym("A"), Sym("B"))
    )
    g_pair = PairSchema(
        MApp(2, Sym("A"), Sym("B"), Var("y")),
        MApp(2, Sym("A"), Sym("B"), Var("y"))
    )
    h_pair = PairSchema(
        MApp(3, Sym("A"), Sym("B"), Var("y")),
        MApp(3, Sym("A"), Sym("B"), Var("z"))
    )
    return NestedCandidate(
        "nested_M2_in_F_arg1",
        f_pair, g_pair, h_pair,
        nesting_positions=[(1, "arg1", 2)]
    )

def nested_schema_2() -> NestedCandidate:
    """
    Nest M_3 in the first argument of M_1 at stage F.
    
    F: M_1 @ (M_3 @ x @ x @ C) @ A @ B
    G: M_2 @ A @ B @ y
    H: M_3 @ A @ B @ y / z
    """
    f_pair = PairSchema(
        MApp(1, MApp(3, Var("x"), Var("x"), Sym("C")), Sym("A"), Sym("B")),
        MApp(1, MApp(3, Var("x"), Var("x"), Sym("C")), Sym("A"), Sym("B"))
    )
    g_pair = PairSchema(
        MApp(2, Sym("A"), Sym("B"), Var("y")),
        MApp(2, Sym("A"), Sym("B"), Var("y"))
    )
    h_pair = PairSchema(
        MApp(3, Sym("A"), Sym("B"), Var("y")),
        MApp(3, Sym("A"), Sym("B"), Var("z"))
    )
    return NestedCandidate(
        "nested_M3_in_F_arg1",
        f_pair, g_pair, h_pair,
        nesting_positions=[(1, "arg1", 3)]
    )

def nested_schema_3() -> NestedCandidate:
    """
    Nest operations in second argument of stage F and first of stage G.
    
    F: M_1 @ x @ (M_2 @ A @ B @ y) @ B [y is free here, tricky]
    G: M_2 @ (M_3 @ A @ B @ z) @ B @ y
    H: M_3 @ A @ B @ y / z
    
    More aggressive: tries to create cascading structure.
    """
    # This one is trickier since we need to thread free variables correctly
    f_pair = PairSchema(
        MApp(1, Var("x"), MApp(2, Sym("A"), Sym("B"), Var("y")), Sym("B")),
        MApp(1, Var("x"), MApp(2, Sym("A"), Sym("B"), Var("y")), Sym("B"))
    )
    g_pair = PairSchema(
        MApp(2, MApp(3, Sym("A"), Sym("B"), Var("z")), Sym("B"), Var("y")),
        MApp(2, MApp(3, Sym("A"), Sym("B"), Var("z")), Sym("B"), Var("y"))
    )
    h_pair = PairSchema(
        MApp(3, Sym("A"), Sym("B"), Var("y")),
        MApp(3, Sym("A"), Sym("B"), Var("z"))
    )
    return NestedCandidate(
        "nested_cascading_M2_M3",
        f_pair, g_pair, h_pair,
        nesting_positions=[(1, "arg2", 2), (2, "arg1", 3)]
    )

def nested_schema_4() -> NestedCandidate:
    """
    Carefully designed to create structural distinctness.
    
    F: M_1 @ x @ A @ (M_3 @ x @ x @ B)  -- third arg is M_3
    G: M_2 @ A @ (M_1 @ y @ y @ B) @ y
    H: M_3 @ A @ B @ y / z
    """
    f_pair = PairSchema(
        MApp(1, Var("x"), Sym("A"), MApp(3, Var("x"), Var("x"), Sym("B"))),
        MApp(1, Var("x"), Sym("A"), MApp(3, Var("x"), Var("x"), Sym("B")))
    )
    g_pair = PairSchema(
        MApp(2, Sym("A"), MApp(1, Var("y"), Var("y"), Sym("B")), Var("y")),
        MApp(2, Sym("A"), MApp(1, Var("y"), Var("y"), Sym("B")), Var("y"))
    )
    h_pair = PairSchema(
        MApp(3, Sym("A"), Sym("B"), Var("y")),
        MApp(3, Sym("A"), Sym("B"), Var("z"))
    )
    return NestedCandidate(
        "nested_staggered_M1_M3",
        f_pair, g_pair, h_pair,
        nesting_positions=[(1, "arg3", 3), (2, "arg2", 1)]
    )

def nested_schema_5() -> NestedCandidate:
    """
    The user's specific suggestion: M_i (M_j xxy) ... (M_j xxy)
    
    F: M_1 @ (M_2 @ x @ x @ y) @ (M_2 @ x @ x @ y) @ B
    G: M_2 @ A @ (M_3 @ y @ y @ z) @ (M_3 @ y @ y @ z)
    H: M_3 @ A @ B @ y / z (or similar)
    """
    # Applying the exact pattern M_i(M_j x x y)
    f_pair = PairSchema(
        MApp(1, MApp(2, Var("x"), Var("x"), Var("y")), 
             MApp(2, Var("x"), Var("x"), Var("y")), Sym("B")),
        MApp(1, MApp(2, Var("x"), Var("x"), Var("y")), 
             MApp(2, Var("x"), Var("x"), Var("y")), Sym("B"))
    )
    g_pair = PairSchema(
        MApp(2, Sym("A"), MApp(3, Var("y"), Var("y"), Var("z")),
             MApp(3, Var("y"), Var("y"), Var("z"))),
        MApp(2, Sym("A"), MApp(3, Var("y"), Var("y"), Var("z")),
             MApp(3, Var("y"), Var("y"), Var("z")))
    )
    h_pair = PairSchema(
        MApp(3, Sym("A"), Sym("B"), Var("y")),
        MApp(3, Sym("A"), Sym("B"), Var("z"))
    )
    return NestedCandidate(
        "user_suggestion_nested_pattern",
        f_pair, g_pair, h_pair,
        nesting_positions=[(1, "arg1_and_arg2", 2), (2, "arg2_and_arg3", 3)]
    )

# ============================================================================
# Symbolic evaluation for collapse detection
# ============================================================================

def substitute_in_term(term: Term, subst: dict) -> Term:
    """Apply substitution {sym -> term} in a term."""
    if isinstance(term, Var):
        return term
    elif isinstance(term, Sym):
        return subst.get(term.name, term)
    elif isinstance(term, MApp):
        return MApp(
            term.i,
            substitute_in_term(term.arg1, subst),
            substitute_in_term(term.arg2, subst),
            substitute_in_term(term.arg3, subst)
        )
    else:
        return term

def apply_eq_step_attempt(term: Term, step_i: int) -> Optional[Term]:
    """
    Try to apply Eq_step at position i to a term.
    Eq_step: M_i @ x @ x @ z = M_{i+1} @ x @ z @ z
    
    Returns the simplified term if the pattern matches, None otherwise.
    """
    if not isinstance(term, MApp):
        return None
    
    if term.i == step_i:
        # Check if it's M_i @ ? @ ? @ ?
        if (isinstance(term.arg1, Var) or isinstance(term.arg1, Sym)) and \
           (isinstance(term.arg2, Var) or isinstance(term.arg2, Sym)) and \
           (isinstance(term.arg3, Var) or isinstance(term.arg3, Sym)):
            # Simple check: if arg1 == arg2, this could match Eq_step
            if str(term.arg1) == str(term.arg2):
                # Pattern M_i @ X @ X @ Z matches
                return MApp(step_i + 1, term.arg1, term.arg3, term.arg3)
    
    return None

def check_structural_collapse(candidate: NestedCandidate) -> dict:
    """
    Check if the candidate schema collapses when A = B.
    
    Returns a dict with analysis keys like:
    - 'collapsed_to_same': True if B and C both reduce to f(z,z) after A=B
    - 'b_form_after_ab': symbolic representation of B after A=B  
    - 'c_form_after_ab': symbolic representation of C after A=B
    - 'structural_distinct': True if B and C remain different
    """
    # Substitute A = B in all schemas
    ab_subst = {"A": Sym("B")}
    
    g_after_ab = PairSchema(
        substitute_in_term(candidate.g_schema.left, ab_subst),
        substitute_in_term(candidate.g_schema.right, ab_subst)
    )
    
    h_after_ab = PairSchema(
        substitute_in_term(candidate.h_schema.left, ab_subst),
        substitute_in_term(candidate.h_schema.right, ab_subst)
    )
    
    g_str = str(g_after_ab)
    h_str = str(h_after_ab)
    
    # Check for the collapse pattern: both reduce to f(z,z)
    # This is a heuristic check
    is_collapsed = (
        "M[3]" in g_str and "B" in g_str and len(g_str) < 40  # Short, collapsed form
    ) or (
        g_str == h_str  # Already identical (worst case)
    )
    
    return {
        "candidate_name": candidate.name,
        "b_form_after_ab": str(g_after_ab),
        "c_form_after_ab": str(h_after_ab),
        "likely_collapsed": is_collapsed,
        "forms_identical": g_str == h_str,
        "complexity_b": len(g_str),
        "complexity_c": len(h_str)
    }

# ============================================================================
# Main search and analysis
# ============================================================================

def main():
    candidates = [
        rigid_schema_n3(),
        nested_schema_1(),
        nested_schema_2(),
        nested_schema_3(),
        nested_schema_4(),
        nested_schema_5(),
    ]
    
    print("=" * 80)
    print("NESTED M OPERATOR SCHEMA SEARCH FOR n=3")
    print("=" * 80)
    print()
    
    results = []
    
    for candidate in candidates:
        print(f"Candidate: {candidate.name}")
        print("-" * 80)
        print(candidate.describe())
        print()
        
        analysis = check_structural_collapse(candidate)
        results.append(analysis)
        
        print(f"B after A=B:   {analysis['b_form_after_ab']}")
        print(f"C after A=B:   {analysis['c_form_after_ab']}")
        print(f"Likely collapsed: {analysis['likely_collapsed']}")
        print(f"Forms identical: {analysis['forms_identical']}")
        print(f"Complexity (|B|={analysis['complexity_b']}, |C|={analysis['complexity_c']})")
        print()
    
    print("=" * 80)
    print("SUMMARY")
    print("=" * 80)
    print()
    
    # Rank by complexity difference and non-collapse
    ranked = sorted(results, key=lambda r: (
        r['forms_identical'],  # False (0) is better
        r['likely_collapsed'],  # False is better
        -(r['complexity_b'] + r['complexity_c'])  # Higher complexity (more structure) is better
    ))
    
    for i, result in enumerate(ranked, 1):
        status = "NOT COLLAPSED" if not result['likely_collapsed'] else "LIKELY COLLAPSED"
        print(f"{i}. {result['candidate_name']}: {status}")
        print(f"   Distinctness: {not result['forms_identical']}, Complexity diff: {abs(result['complexity_b'] - result['complexity_c'])}")
    
    # Save detailed results
    with open("nested_schema_analysis.json", "w") as f:
        json.dump(results, f, indent=2)
    print("\nDetailed results saved to nested_schema_analysis.json")

if __name__ == "__main__":
    main()
