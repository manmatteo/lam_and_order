# Model-Feasibility Analysis for the n=3 Mal'cev Identities

## 1. The Problem

We study the **raw Hagemann–Mitschke chain** for n=3 in the lambda calculus:

```
M₁(x, y, y) = x              (head)
M₁(x, x, y) = M₂(x, y, y)   (step, i=1)
M₂(x, x, y) = M₃(x, y, y)   (step, i=2)
M₃(x, x, y) = y              (last)
```

where M₁, M₂, M₃ are closed λ-terms and equality is in the λ-theory.
A variety satisfying these identities has 3-permutable congruences and is
unorderable (every compatible partial order is trivial). If these identities
are consistent with the λ-calculus, then there exist absolutely unorderable
combinatory algebras and the order-incompleteness conjecture is resolved.

**Known results** (Selinger 2003, Carraro–Salibra 2013):

- For **n=2** (a single Mal'cev term): inconsistent with CL (Plotkin–Simpson).
- For **n=3**: inconsistent with CL (Plotkin–Selinger).
- For **n≥4**: **open** — neither consistency nor inconsistency is known.
- The CL inconsistency proofs use CL-specific combinatory completeness
  (every term is representable as a combinator applied to S and K), which does
  not transfer directly to the λ-calculus setting.

The question is: **are the n=3 identities consistent with the λ-calculus?**


## 2. The Coq Reduction: What Has Been Proved

The Coq development in `theories/Inconsistency_N3_Nested.v` establishes a
sharp conditional reduction. Starting from the n=3 chain axioms and the
μ (fixed-point) operator:

### 2.1 The residual operator

Define:

```
red_op(x, z) := M₂(x, M₃(x, z, z), M₃(x, z, z))
```

### 2.2 The head residual (Proved)

**Theorem** (`head_residual_n3`):
```
∀x.  x = μz. red_op(x, z)
```

That is, every element x is the fixed point of `z ↦ red_op(x, z)`.
This is a non-trivial consequence of the chain axioms plus μ-semantics.

### 2.3 The equivalence (Proved)

**Theorem** (`inconsistency_iff_red_op_collapse`):
```
(∀x. μz. red_op(x,z) = μz. z)  ↔  (∀x. μz. z = x)
```

So the n=3 identities are **inconsistent if and only if** every element's
residual fixed point collapses to ω = μz. z.

### 2.4 The diagonal-bridge equivalence (Proved)

**Theorem** (`inconsistency_iff_diagonal_bridges`):
```
(diagonal_M₂ ∧ diagonal_M₃)  ↔  inconsistency
```

where:
- `diagonal_M₂`: ∀x. μz. M₂(x,z,z) = μy. μz. M₂(x,y,z)
- `diagonal_M₃`: ∀x. μz. M₃(x,z,z) = μy. μz. M₃(x,y,z)

These "diagonal bridges" assert that certain iterated fixed points collapse
to diagonal fixed points — equivalently, that diagonal fixed points are
unique for each Mi.

### 2.5 What remains unproved

Neither the red_op collapse nor the diagonal bridges have been derived.
All attempts to prove them (or their negations) have stalled. The P₃, T₃, S₃
operator explorations in the same file are incomplete, with key lemmas
`Admitted`.


## 3. The ATP Separation Evidence

### 3.1 Architecture of the FOF abstraction

The ATP benchmarks encode the chain axioms as first-order equational axioms
over uninterpreted ternary functions m1, m2, m3, with a binary function f
representing the specific λ-term and Skolemised fixed-point witnesses for
the μ-constructions. This abstraction **discards**:

- μ-semantics (no fixed-point axiom scheme),
- β-reduction and λ-term structure,
- the global structure of the λ-calculus (Scott topology, sensibility, etc.).

### 3.2 What the FOF proofs establish

| Result | Status |
|--------|--------|
| Core n=3 chain axioms alone | Consistent (Satisfiable) |
| First bridge A = B | **Theorem** (provable from chain axioms alone) |
| Second bridge B = C | CounterSatisfiable (not provable) |
| Diagonal fixed-point uniqueness → second bridge | **Theorem** |
| Either one-sided inner collapse alone | CounterSatisfiable |
| Both inner collapses together → right-component | **Theorem** |

### 3.3 Model-search separation (14 benchmarks, all Satisfiable)

Across four ultra-hard coupled witness systems (coupled_10, coupled_100,
coupled_10000, coupled_10001), we tested negations of:

- Endpoint component equalities
- One-sided inner collapses (m3(b,c,c)=b, m3(c,b,c)=c, etc.)
- Paired inner collapse conjunctions

**Every single negation is Satisfiable.** The FOF abstraction admits models
where each of these trigger principles fails, even in the presence of the
full coupled post-bridge witness system.

### 3.4 The red_op bottleneck experiment (new, this session)

We encoded the Coq-derived red_op bottleneck directly in FOF:

| Benchmark | Result | Interpretation |
|-----------|--------|----------------|
| Chain + fp property → r(x)=x | **CounterSatisfiable** | head_residual needs μ-semantics |
| Chain + algebraic collapse → triviality | **CounterSatisfiable** | collapse alone is not enough without μ |
| Chain + ¬collapse | **Satisfiable** | chain axioms allow collapse to fail |
| Chain + fp + head_residual + collapse → triviality | **Theorem** | full Coq chain correctly captured |

**Critical finding**: The μ/fixed-point semantics is doing essential work at
**both junctions** of the Coq reduction chain:

1. **Junction 1** (head_residual): the chain axioms alone do NOT force the
   fixed point of red_op(x,−) to be x. The μ-operator's semantics is needed.
2. **Junction 2** (collapse → triviality): even assuming the algebraic form
   of the red_op collapse (∀x. m2(x, m3(x,ω,ω), m3(x,ω,ω)) = ω), this
   does NOT force triviality without the head_residual linking r(x) to x.

Only when both μ-derived facts are present (head_residual + collapse) does
triviality follow.


## 4. The CL vs. λ-Calculus Gap

The Carraro–Salibra paper reports that Plotkin–Selinger proved n=3
inconsistency in **combinatory logic**. The proof technique (attributed to
Plotkin–Simpson for n=2) works as follows:

1. Define D ≡ μy. μx. Θxy (with Θ playing the role of the subtraction operator).
2. Compute D in two ways using the subtractive equations, getting D = O and D = YI.
3. Conclude O = YI = Ω.

This technique relies on:
- **Combinatory completeness**: every function is definable as a combinator,
  allowing explicit representations of the Mi terms.
- **Specific fixed-point combinators**: the Curry Y combinator satisfies YI = Ω.

In the λ-calculus setting:
- Combinatory completeness holds (λ-definability), but the reduction theory
  is different (β-reduction vs. weak reduction in CL).
- The specific identities O = YI hold for the Curry Y, but might not hold for
  all fixed-point combinators.
- The μ-operator in the Coq development abstracts over the choice of
  fixed-point combinator.

The CL proof does NOT directly transfer because:
- CL equations are stated for all combinatory terms; λ-calculus equations are
  stated for all λ-terms.
- The extensionality properties differ.
- The specific term identities used in the CL proof may not hold in
  λβ or λβη.

This gap is the fundamental reason the n=3 question remains open for λ-calculus
even though it is settled for CL.


## 5. Synthesis: What Would a Model Require?

### 5.1 The three layers of obstruction

To build a model of the n=3 chain in the λ-calculus, one must find closed
λ-terms M₁, M₂, M₃ satisfying all four chain equations. The obstructions
organize into three layers:

**Layer 1 (Algebraic)**: The purely equational consequences of the chain
axioms. The FOF evidence shows these are consistent — the algebraic layer
alone does not force triviality. ✓ No obstruction here.

**Layer 2 (Fixed-point interaction)**: The interplay between the chain axioms
and the μ/fixed-point semantics. The Coq reductions show that this
interaction produces non-trivial constraints:
- Every x is a fixed point of red_op(x,−).
- Inconsistency is equivalent to all these fixed points collapsing to ω.
- This collapse is equivalent to certain diagonal-bridge properties of M₂, M₃.

The ATP experiments show that Layer 2 constraints are NOT consequences of
Layer 1 alone: the fixed-point semantics is doing essential, irreducible work.

**Layer 3 (λ-term structure)**: The specific structure of λ-terms — solvability,
head normal forms, Böhm trees, the topology of models. The CL inconsistency
proof operates at this layer. The open question is whether the Layer 3
structure of λ-calculus (as opposed to CL) forces the diagonal bridges.

### 5.2 Evidence for consistency (model existence)

1. **FOF consistency**: The algebraic skeleton of the chain is consistent.
   Not just marginally — it stays consistent even when enriched with complex
   coupled witness systems and even when specific trigger principles are
   explicitly negated.

2. **Separation at both μ-junctions**: The μ-semantics is needed at both
   steps of the Coq reduction. In FOF, neither the head_residual nor the
   collapse-to-triviality step works on its own. This means a potential model
   has "room" at two independent points.

3. **Failure of all local forcing**: Across 14 model-search benchmarks on
   four structurally distinct ultra-hard witness families, no local algebraic
   principle was ever forced by the raw system. The FOF models consistently
   find ways to satisfy the coupled systems while violating any particular
   trigger.

4. **CL ≠ λ**: The CL inconsistency proof does not transfer. The gap is
   real and well-documented in the literature.

### 5.3 Evidence for inconsistency (no model)

1. **CL precedent**: n=2 and n=3 are inconsistent with CL. The general
   pattern suggests that small n values create too much constraint.

2. **Coq reduction is tight**: The reduction to red_op collapse / diagonal
   bridges is an exact biconditional, not a one-directional sufficient
   condition. If a model exists, it must specifically avoid the diagonal
   bridges — the Mi terms must have the property that their diagonal fixed
   points are NOT unique (or equivalently, that the iterated double fixed
   point differs from the diagonal one).

3. **No finite model**: The λ-calculus is inherently infinite (it contains
   all Church numerals, all fixed-point combinators, etc.). Any model must
   be infinite and must respect the full β/βη-equational theory. This
   severely limits the construction methods.

4. **Topological obstructions**: The Carraro–Salibra paper proves theory-
   incompleteness for topological models that are not T₂½-separated at Ω.
   This rules out large classes of models as candidates.

### 5.4 The critical question

The consistency/inconsistency question reduces to:

> **In the λ-calculus, can ternary terms M₂, M₃ satisfying the chain step
> equations have the property that the diagonal fixed point of x ↦ Mi(a,x,x)
> is NON-unique for some a?**

If yes for at least one a: the diagonal bridges fail, red_op doesn't collapse,
and the chain is consistent → a model exists.

If no (diagonal fixed points are always unique for chain-satisfying terms):
the diagonal bridges hold, red_op collapses, and the chain is inconsistent.

The FOF evidence shows that the algebraic constraints alone permit non-unique
diagonal fixed points. The question is whether the λ-calculus's specific
fixed-point structure (Böhm trees, solvability, head reduction) forces
uniqueness.


## 6. Assessment and Promising Directions

### 6.1 Overall assessment

The evidence is **mildly consistency-leaning** at the structural level:

- The algebraic skeleton is robustly consistent.
- The μ-semantic bottleneck is precisely localized (diagonal-bridge uniqueness).
- The CL proof does not transfer.
- Multiple independent trigger negations remain satisfiable uniformly.

However, this must be tempered by:

- No construction of an actual model has been achieved, even partially.
- The CL precedent (inconsistency for n=2,3) is a serious warning.
- The gap between FOF and λ-calculus is exactly the fixed-point theory,
  which is precisely where the obstruction lives.

### 6.2 Most promising routes to a model

1. **Scott-domain construction**: Build a specific continuous lattice model
   where three continuous functions play the roles of M₁, M₂, M₃. The
   challenge is the topological obstruction from the paper (non-T₂½ models
   are excluded). A sufficiently well-separated model (e.g., a filter model
   or a graph model with careful intersection type discipline) might work.

2. **Term-model approach**: Extend an existing λ-theory by the chain
   equations and prove consistency via Church-Rosser or Jacopini–Kuper-style
   reduction techniques. The paper uses exactly this technique for the
   subtractive equations (λπφ). The main difficulty is that the chain
   equations are more complex than the subtractive ones.

3. **Partial model / approximation**: Construct a model that satisfies the
   chain equations on a restricted fragment (e.g., on unsolvable terms, or
   on normal forms) and then extend. The Coq P₃/T₃/S₃ explorations can be
   seen as attempts in this direction.

### 6.3 Most promising routes to an inconsistency proof

1. **Generalize the CL proof**: Identify exactly which CL-specific properties
   the Plotkin–Selinger proof uses and check whether λ-calculus analogues
   hold. The key step is likely the construction of a diagonal term D that
   simultaneously satisfies two conflicting identities.

2. **Prove the diagonal bridges directly**: Show that for any λ-terms M₂, M₃
   satisfying the step equations, μz. Mi(a,z,z) = μy. μz. Mi(a,y,z) for
   all a. This would require a structural analysis of fixed points of
   λ-definable ternary functions.

3. **Böhm tree analysis**: Analyze the Böhm trees of M₁, M₂, M₃ forced by
   the chain equations and show that their structure is incompatible with the
   existence of non-unique diagonal fixed points.


## 7. Summary of Key Data Points

| Source | Finding | Implication |
|--------|---------|-------------|
| Coq | red_op collapse ↔ inconsistency | sharp biconditional reduction |
| Coq | diagonal bridges ↔ inconsistency | alternative characterization |
| ATP (§3-§4) | A=B is Theorem, B=C is CounterSat | first bridge easy, second is the wall |
| ATP (§5) | diagonal fp uniqueness → B=C | uniqueness is sufficient |
| ATP (§12) | both inner collapses → component | conjunction is the threshold |
| ATP (§13-§15) | 14/14 trigger negations Sat | no local forcing in FOF |
| ATP (new) | head_residual needs μ | Layer 2 is irreducible from Layer 1 |
| ATP (new) | collapse alone ≠ triviality | μ does essential work at both junctions |
| Paper | CL n=2,3 inconsistent | serious precedent |
| Paper | n≥4 open | the pattern breaks at some point |
| Paper | CL ≠ λ for these purposes | the gap is real |
