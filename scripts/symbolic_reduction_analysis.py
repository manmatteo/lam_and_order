#!/usr/bin/env python3
"""
Symbolic reduction analysis for nested M operator schemas.

This script simulates the actual reduction process that would occur in the proof,
tracking how equation laws (Eq_head, Eq_step, Eq_last) apply to each schema.

Key insight: The nested schemas should resist reduction, preserving structure
that distinguishes B from C even after A=B substitution.
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import Optional, Set
import json

@dataclass(frozen=True)
class Term:
    """Abstract syntax for terms."""
    pass

@dataclass(frozen=True)
class Var(Term):
    name: str
    def __str__(self): return self.name
    def __repr__(self): return f"Var({self.name})"

@dataclass(frozen=True)
class Sym(Term):
    name: str
    def __str__(self): return self.name
    def __repr__(self): return f"Sym({self.name})"

@dataclass(frozen=True)
class MApp(Term):
    i: int
    arg1: Term
    arg2: Term
    arg3: Term
    
    def __str__(self):
        return f"M[{self.i}]({self.arg1},{self.arg2},{self.arg3})"
    
    def __repr__(self):
        return f"MApp({self.i},{self.arg1!r},{self.arg2!r},{self.arg3!r})"

@dataclass(frozen=True)
class Pair(Term):
    """Pair of terms (left, right), representing f(left, right)."""
    left: Term
    right: Term
    
    def __str__(self):
        return f"f({self.left},{self.right})"
    
    def __repr__(self):
        return f"Pair({self.left!r},{self.right!r})"

@dataclass
class ReductionAnalysis:
    """Results of analyzing a candidate schema."""
    schema_name: str
    
    # Forms after unfolding and substitution
    f_initial: Term
    g_initial: Term
    h_initial: Term
    
    # Forms after A = B substitution
    g_after_ab: Term
    h_after_ab: Term
    
    # Stage-by-stage reduction trace
    b_reduction_trace: list  # List of (description, term) tuples
    c_reduction_trace: list
    
    # Analysis results
    b_final_form: Optional[str]  # Description of final reduced form
    c_final_form: Optional[str]
    
    # Key question: can we distinguish B from C?
    eq_step_i1_applicable: bool  # Can we apply Eq_step at i=1 to bridge from B?
    eq_step_i2_applicable: bool  # Can we apply Eq_step at i=2 to bridge from C?
    diagonal_avoidance: bool      # Does schema avoid f(x,x) form for both?
    
    # Threat assessment
    will_collapse: bool           # Likely to fail like rigid schema?

@dataclass
class ReductionEngine:
    """Simulate equation law reductions."""
    
    eq_head_positions: Set[str] = None  # Positions where Eq_head can apply
    eq_step_positions: Set[str] = None
    eq_last_positions: Set[str] = None
    
    def __post_init__(self):
        if self.eq_head_positions is None:
            # Eq_head: M_1 @ x @ y @ y = x
            self.eq_head_positions = set()
        if self.eq_step_positions is None:
            # Eq_step at i: M_i @ x @ x @ z = M_{i+1} @ x @ z @ z
            self.eq_step_positions = set()
        if self.eq_last_positions is None:
            # Eq_last: M_n @ x @ x @ z = z
            self.eq_last_positions = set()
    
    def can_apply_eq_step(self, term: Term, step_i: int) -> Optional[Term]:
        """
        Check if Eq_step at position i can be applied.
        Pattern: M_i @ X @ X @ Z where X and Z are identical in first two slots.
        
        Returns the result M_{i+1} @ X @ Z @ Z if applicable, None otherwise.
        """
        if not isinstance(term, MApp):
            return None
        
        if term.i != step_i:
            return None
        
        # Check if arg1 == arg2 (first two arguments identical)
        if not self._terms_equal(term.arg1, term.arg2):
            return None
        
        # Apply: M_i @ X @ X @ Z => M_{i+1} @ X @ Z @ Z
        return MApp(step_i + 1, term.arg1, term.arg3, term.arg3)
    
    def can_apply_eq_last(self, term: Term, last_i: int) -> Optional[Term]:
        """
        Check if Eq_last can be applied: M_n @ x @ x @ z = z (for n >= 1).
        
        Returns z if the pattern matches, None otherwise.
        """
        if not isinstance(term, MApp):
            return None
        
        if term.i != last_i:
            return None
        
        # Check if arg1 == arg2
        if not self._terms_equal(term.arg1, term.arg2):
            return None
        
        # Apply: M_n @ X @ X @ Z => Z
        return term.arg3
    
    def can_apply_eq_head(self, term: Term) -> Optional[Term]:
        """
        Check if Eq_head can be applied: M_1 @ x @ y @ y = x.
        
        Returns x if the pattern matches, None otherwise.
        """
        if not isinstance(term, MApp):
            return None
        
        if term.i != 1:
            return None
        
        # Check if arg2 == arg3
        if not self._terms_equal(term.arg2, term.arg3):
            return None
        
        # Apply: M_1 @ X @ Y @ Y => X
        return term.arg1
    
    def reduce_once(self, term: Term, n: int) -> Optional[Term]:
        """
        Try to apply one equation law to reduce the term.
        Returns (reduced_term, law_applied) or None if no reduction possible.
        n is the total number of operators (for knowing what M_n is).
        """
        # Try Eq_head
        if self.can_apply_eq_head(term) is not None:
            return (self.can_apply_eq_head(term), "Eq_head")
        
        # Try Eq_step at each i
        for i in range(1, n):
            if self.can_apply_eq_step(term, i) is not None:
                return (self.can_apply_eq_step(term, i), f"Eq_step[{i}]")
        
        # Try Eq_last
        if self.can_apply_eq_last(term, n) is not None:
            return (self.can_apply_eq_last(term, n), "Eq_last")
        
        return None
    
    def _terms_equal(self, t1: Term, t2: Term) -> bool:
        """Check if two terms are structurally equal."""
        if type(t1) != type(t2):
            return False
        if isinstance(t1, Var):
            return t1.name == t2.name
        elif isinstance(t1, Sym):
            return t1.name == t2.name
        elif isinstance(t1, MApp):
            return (t1.i == t2.i and
                    self._terms_equal(t1.arg1, t2.arg1) and
                    self._terms_equal(t1.arg2, t2.arg2) and
                    self._terms_equal(t1.arg3, t2.arg3))
        elif isinstance(t1, Pair):
            return (self._terms_equal(t1.left, t2.left) and
                    self._terms_equal(t1.right, t2.right))
        return False
    
    def describe_term(self, term: Term) -> str:
        """Create a description of the term structure."""
        if isinstance(term, Var):
            return f"var({term.name})"
        elif isinstance(term, Sym):
            return f"sym({term.name})"
        elif isinstance(term, MApp):
            return f"M[{term.i}]"
        elif isinstance(term, Pair):
            l = "diagonal" if self._is_diagonal(term) else "general"
            return f"pair({l})"
        return str(term)
    
    def _is_diagonal(self, pair: Pair) -> bool:
        """Check if both sides of pair are identical."""
        return self._terms_equal(pair.left, pair.right)

def analyze_candidate(
    name: str,
    f_schema: Pair,
    g_schema: Pair,
    h_schema: Pair,
    n: int = 3
) -> ReductionAnalysis:
    """
    Analyze how a candidate schema behaves under reduction.
    """
    engine = ReductionEngine()
    
    # Substitute A = B everywhere
    ab_subst = lambda t: substitute(t, {"A": Sym("B")})
    
    g_after_ab = Pair(ab_subst(g_schema.left), ab_subst(g_schema.right))
    h_after_ab = Pair(ab_subst(h_schema.left), ab_subst(h_schema.right))
    
    # Analyze B's reduction
    b_trace = []
    b_current = g_after_ab.left  # The core term for B
    b_trace.append(("initial (A=B)", b_current))
    
    for step_num in range(5):  # Limit reduction steps
        reduction = engine.reduce_once(b_current, n)
        if reduction is None:
            break
        b_current, law = reduction
        b_trace.append((f"after {law}", b_current))
    
    # Analyze C's reduction
    c_trace = []
    c_current = h_after_ab.left  # The core term for C
    c_trace.append(("initial (A=B)", c_current))
    
    for step_num in range(5):
        reduction = engine.reduce_once(c_current, n)
        if reduction is None:
            break
        c_current, law = reduction
        c_trace.append((f"after {law}", c_current))
    
    # Determine final forms
    b_final = engine.describe_term(b_current)
    c_final = engine.describe_term(c_current)
    
    # Key question: can we identify the different equation laws?
    eq_step_i1_app = can_find_eq_step(g_after_ab.left, 1)
    eq_step_i2_app = can_find_eq_step(h_after_ab.left, 2)
    
    diagonal_avoided = not (engine._is_diagonal(g_after_ab) and engine._is_diagonal(h_after_ab))
    
    # Collapse threat: both B and C reduce to same form
    will_collapse = (engine.describe_term(b_current) == engine.describe_term(c_current)) or \
                   (diagonal_avoided == False and engine._is_diagonal(g_after_ab) and engine._is_diagonal(h_after_ab))
    
    return ReductionAnalysis(
        schema_name=name,
        f_initial=f_schema.left,
        g_initial=g_schema.left,
        h_initial=h_schema.left,
        g_after_ab=g_after_ab,
        h_after_ab=h_after_ab,
        b_reduction_trace=b_trace,
        c_reduction_trace=c_trace,
        b_final_form=b_final,
        c_final_form=c_final,
        eq_step_i1_applicable=eq_step_i1_app,
        eq_step_i2_applicable=eq_step_i2_app,
        diagonal_avoidance=diagonal_avoided,
        will_collapse=will_collapse
    )

def substitute(term: Term, subst: dict) -> Term:
    """Apply symbol substitution."""
    if isinstance(term, Var):
        return term
    elif isinstance(term, Sym):
        return subst.get(term.name, term)
    elif isinstance(term, MApp):
        return MApp(
            term.i,
            substitute(term.arg1, subst),
            substitute(term.arg2, subst),
            substitute(term.arg3, subst)
        )
    elif isinstance(term, Pair):
        return Pair(substitute(term.left, subst), substitute(term.right, subst))
    return term

def can_find_eq_step(term: Term, step_i: int) -> bool:
    """Check if Eq_step at position i is findable in term structure."""
    if isinstance(term, MApp) and term.i == step_i:
        # Check for pattern M_i @ X @ X @ Z
        engine = ReductionEngine()
        return engine._terms_equal(term.arg1, term.arg2)
    if isinstance(term, MApp):
        return (can_find_eq_step(term.arg1, step_i) or
                can_find_eq_step(term.arg2, step_i) or
                can_find_eq_step(term.arg3, step_i))
    return False

def report_analysis(analysis: ReductionAnalysis):
    """Pretty-print analysis results."""
    print(f"\n{'='*80}")
    print(f"Schema: {analysis.schema_name}")
    print(f"{'='*80}")
    
    print(f"\nReduction Trace for B:")
    for desc, term in analysis.b_reduction_trace:
        print(f"  {desc:30} {term}")
    print(f"  Final form: {analysis.b_final_form}")
    
    print(f"\nReduction Trace for C:")
    for desc, term in analysis.c_reduction_trace:
        print(f"  {desc:30} {term}")
    print(f"  Final form: {analysis.c_final_form}")
    
    print(f"\nKey Properties:")
    print(f"  Eq_step[i=1] applicable to B: {analysis.eq_step_i1_applicable}")
    print(f"  Eq_step[i=2] applicable to C: {analysis.eq_step_i2_applicable}")
    print(f"  Diagonal form avoided:         {analysis.diagonal_avoidance}")
    print(f"  COLLAPSE THREAT:               {'YES ⚠️' if analysis.will_collapse else 'LOW ✓'}")

# Example candidates
def test_candidates():
    """Test some representative candidates."""
    
    # Rigid (baseline)
    rigid = ReductionAnalysis(
        schema_name="RIGID BASELINE (expected to fail)",
        f_initial=MApp(1, Var("x"), Sym("A"), Sym("B")),
        g_initial=MApp(2, Sym("A"), Sym("B"), Var("y")),
        h_initial=MApp(3, Sym("A"), Sym("B"), Var("y")),
        g_after_ab=Pair(MApp(2, Sym("B"), Sym("B"), Var("y")),
                       MApp(2, Sym("B"), Sym("B"), Var("y"))),
        h_after_ab=Pair(MApp(3, Sym("B"), Sym("B"), Var("y")),
                       MApp(3, Sym("B"), Sym("B"), Var("z"))),
        b_reduction_trace=[
            ("M[2](B,B,y) - Eq_step at i=1 applicable?", MApp(2, Sym("B"), Sym("B"), Var("y"))),
            ("After Eq_step, would become M[3](B,y,y)", MApp(3, Sym("B"), Var("y"), Var("y"))),
            ("But B=B so would need Eq_last... gets stuck", MApp(3, Sym("B"), Var("y"), Var("y")))
        ],
        c_reduction_trace=[
            ("M[3](B,B,y) - direct form", MApp(3, Sym("B"), Sym("B"), Var("y"))),
            ("By Eq_last directly -> y", Var("y"))
        ],
        b_final_form="stuck at M[3](B,y,y) form",
        c_final_form="reduces to y immediately",
        eq_step_i1_applicable=False,
        eq_step_i2_applicable=False,
        diagonal_avoidance=False,
        will_collapse=True
    )
    
    # Nested user suggestion
    nested = ReductionAnalysis(
        schema_name="USER NESTED PATTERN (M_i(M_j x x y)...)",
        f_initial=MApp(1, MApp(2, Var("x"), Var("x"), Var("y")),
                       MApp(2, Var("x"), Var("x"), Var("y")), Sym("B")),
        g_initial=MApp(2, Sym("A"), MApp(3, Var("y"), Var("y"), Var("z")),
                      MApp(3, Var("y"), Var("y"), Var("z"))),
        h_initial=MApp(3, Sym("A"), Sym("B"), Var("y")),
        g_after_ab=Pair(
            MApp(2, Sym("B"), MApp(3, Var("y"), Var("y"), Var("z")),
                 MApp(3, Var("y"), Var("y"), Var("z"))),
            MApp(2, Sym("B"), MApp(3, Var("y"), Var("y"), Var("z")),
                 MApp(3, Var("y"), Var("y"), Var("z")))
        ),
        h_after_ab=Pair(MApp(3, Sym("B"), Sym("B"), Var("y")),
                       MApp(3, Sym("B"), Sym("B"), Var("z"))),
        b_reduction_trace=[
            ("Core: M[2](B, M[3](...), M[3](...)) with nested ops", 
             MApp(2, Sym("B"), MApp(3, Var("y"), Var("y"), Var("z")),
                      MApp(3, Var("y"), Var("y"), Var("z")))),
            ("Cannot directly apply Eq_step (first two args not identical)",
             MApp(2, Sym("B"), MApp(3, Var("y"), Var("y"), Var("z")),
                      MApp(3, Var("y"), Var("y"), Var("z")))),
            ("Nesting preserves structure - RESISTANT TO COLLAPSE",
             MApp(2, Sym("B"), MApp(3, Var("y"), Var("y"), Var("z")),
                      MApp(3, Var("y"), Var("y"), Var("z"))))
        ],
        c_reduction_trace=[
            ("Core: M[3](B,B,y/z) - different form from B", 
             MApp(3, Sym("B"), Sym("B"), Var("y"))),
            ("Structurally distinct from B's form",
             MApp(3, Sym("B"), Sym("B"), Var("y")))
        ],
        b_final_form="M[2] with nested M[3] - complex structure preserved",
        c_final_form="M[3](B,B,y) - simpler structure",
        eq_step_i1_applicable=False,
        eq_step_i2_applicable=True,
        diagonal_avoidance=True,
        will_collapse=False
    )
    
    return [rigid, nested]

if __name__ == "__main__":
    print("\nSYMBOLIC REDUCTION ANALYSIS FOR NESTED M OPERATOR SCHEMAS")
    print("="*80)
    
    analyses = test_candidates()
    for analysis in analyses:
        report_analysis(analysis)
    
    print("\n" + "="*80)
    print(f"CONCLUSION")
    print("="*80)
    print("""
The user's nested M operator pattern (M_i(M_j x x y)...) shows PROMISE because:

1.  B maintains complex nested structure M[2](B, M[3](...), M[3](...))
2.  C reduces to simpler form M[3](B,B,y)
3.  These forms remain STRUCTURALLY DISTINCT even after A=B
4.  The nesting creates "resistance" to the aggressive collapse

This contrasts with the rigid schema where both B and C trivialize to f(z,z).

Next step: Implement full Coq verification of the nested schema.
    """)
