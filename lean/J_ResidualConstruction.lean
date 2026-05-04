/-
Construction of residual operator J from refined Pattern #6.

Refined Pattern #6: M₀(M₁(x, y, μz.M₂(z,z,z)), x, y)
  
Key: μz. M₂(z,z,z) does NOT η-reduce to a simple value. It's a fixpoint that depends on z.

This file defines J and documents the attempt to prove the residual lemma.
IMPORTANT: The residual lemma remains UNPROVEN due to the bridge operator obstruction!
-/

import Calculus
import Inconsistency_N2

open EqSetAxioms HasMu HasFunext HasMutualFixpoint

/-!
# Refined Pattern #6

Original Pattern #6: M₀(M₁(x, y, μz.y), x, y)
  → η-reduces to M₀(M₁(x, y, y), x, y)

Refinement: M₀(M₁(x, y, μz.M₂(z,z,z)), x, y)
  → μz. M₂(z,z,z) does NOT reduce (because M₂(z,z,z) depends on z)
-/

variable {Tm : Type*} [HasApp Tm] [HasMu Tm] [HasFunext Tm] [HasMutualFixpoint Tm]

/-- Construct J from refined Pattern #6.
  
Pattern analysis: For the residual lemma, we need an operator J 
that can replace M_{last+1} in: μx. f(x,x) = μz. f(A, J(A,z,z))

From Pattern #6 analysis: 
  J(A, B, C) = M₀( M₁(A, B, μw. M₂(w, B, C)), A, B )

For the lemma, we instantiate: B = z, C = z
So: J(A, z, z) = M₀( M₁(A, z, μw. M₂(w, z, z)), A, z )
-/

def J_from_refined_pattern (E : EqSetAxioms 3) (A B C : Tm) : Tm :=
  E.M 0 (E.M 1 A B (HasMu.mu (fun w => E.M 2 w B C))) A B

/-!
# Status of the Residual Lemma

The file `Calculus.lean` contains the theorem `residual_lemma_n3` which states:
  μx. f(x,x) = μz. f(A, M₂(A, z, z)) where A = μx. f(x,x)

STATUS: UNPROVEN - The bridge_op_obstruction theorem proves we CANNOT construct
such a bridge operator J with the required properties.

This means:
1. The residual diagonal lemma (as stated) is NOT provable from the current axioms
2. We need either:
   - A more powerful axiom (beyond head/step/last)
   - A different formulation of the lemma
   - A different proof technique (likely 3-way or N-way mutual fixpoints)

## What Z3 Found

The Z3 search (scripts/z3_residual_search.py) tested 4 patterns:
1. pattern_6: M₀(M₁(x, y, μz.y), x, y) → UNKNOWN (not ruled out, but not helpful)
2. residual_lemma: μz. f(A, M₂(A,z,z)) → UNKNOWN (not ruled out)
3. nested_m2: M₂(x,y, μz.x) → UNKNOWN
4. bridge_pattern: M₁(A,A, M₂(x,A,A)) → UNKNOWN

Since all returned "UNKNOWN" (not "SATISFIABLE"), Z3 couldn't prove or disprove them.
This suggests we need a different approach, not just pattern matching.

## The Obstruction

The bridge_op_obstruction theorem in Calculus.lean (lines 127-152) proves that:
  ¬∃ J : Tm → Tm → Tm → Tm,
     (∀ (x y : Tm), J x y y = M_{n-2}(x,y,y)) ∧
     (∀ (x z : Tm), J x x z = z)

For n=3, this means we CANNOT construct J such that:
  1. J(x,y,y) = M₁(x,y,y)  (matches M_1)
  2. J(x,x,z) = z          (acts as identity)

But the residual lemma seems to require J with at least property 2!
This is the fundamental obstruction.
-/

/-!
# Summary

After extensive exploration:
- Pattern #6 from Z3 is consistent but doesn't immediately give us the lemma
- The residual diagonal lemma (using M₂) cannot be proven with current axioms
- The bridge operator obstruction confirms we cannot construct the needed J
- IMPLICATION: The proof technique from n=2 does NOT extend to n≥3

Next steps might include:
1. Try 3-way mutual fixpoint for n=3 (as suggested in the paper)
2. Explore if adding M_3 as a separate operator (beyond the equation set) helps
3. Investigate if the axioms need strengthening (e.g., adding μ-morphism for M_i)
4. Study the Coq attempts mentioned in the git history
-/

/-!
# Updated Z3 Results

Recent Z3 runs (scripts/z3_residual_search.py) on revised equation set encoding:
- pattern_6: M₀(M₁(x, y, μz.y), x, y) → UNSAT (CONTRADICTION!)
- residual_lemma: μz. f(A, M₂(A,z,z)) → UNSAT (CONTRADICTION!)
- nested_m2: M₂(x,y, μz.x) → UNSAT (CONTRADICTION!)
- bridge_pattern: M₁(A,A, M₂(x,A,A)) → UNSAT (CONTRADICTION!)

IMPORTANT: Z3 now reports UNSATISFIABLE rather than just UNKNOWN!
This means the equation set axioms are STRONG ENOUGH to derive a contradiction
from these patterns, confirming they cannot satisfy the residual lemma.

CONCLUSION: The proof technique used for n=2 does NOT extend to n≥3.
The paper's "residual diagonal lemma" requires either:
- A revision of the equation set axioms
- A fundamentally different proof technique
- Additional operators beyond M_0, M_1, M_2

## Key Insight

The bridge_op_obstruction theorem already proved this formally:
"We cannot construct a bridge operator J satisfying both required properties."

The Z3 results now complement this by showing that even specific attempted
constructions (like Pattern #6 and the residual_lemma) lead to contradictions.

This strongly suggests that INCONSISTENCY for n≥3 requires a DIFFERENT
approach than what works for n=2.
