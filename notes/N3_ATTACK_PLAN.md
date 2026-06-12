# A staged Jacopini–Kuper attack on order-incompleteness (n = 3)

*12 June 2026.  Status: research program with verified scaffolding, not a
solution.  The keystone (Stage 1 confluence) is open.*

## 0. Summary

The open problem is the consistency of the order-3 Hagemann–Mitschke chain
with the lambda calculus.  This note reduces it to a concrete program in the
style of Carraro–Salibra's consistency proof for the subtractive theory
λπφ (LMCS 2013, source in `sources/n-sottrattivo/`), identifies the precise
structural reason their technique fails for n ≤ 2 but has no visible
obstruction for n = 3, and lists the three technical milestones that would
complete a consistency proof — i.e., a positive solution of
order-incompleteness.

## 1. The reduction (mechanized)

`theories/ChainFromSelectors.v`: choose M1 := λxyz.x (a *pure* λ-term).
Then the chain is equivalent to three equations on two oracle terms m2, m3:

    (A)  m2 x y y = x            selector, head m2, pattern (x,y,y)
    (C)  m2 x x y = m3 x y y     bridge, both sides stuck
    (B)  m3 x x y = y            selector, head m3, pattern (x,x,y)

So: **if λβη + (A)+(B)+(C) is consistent for some closed m2, m3, then
order-incompleteness holds** (every model of the resulting theory is
unorderable by `HMUnorderable.v`).

For the oracle terms take two of Carraro–Salibra's zero-terms, e.g.
m2 := Θ₃, m3 := Θ₄: closed unsolvables whose βη-reduction graphs are
disjoint pure cycles, pairwise non-equatable even in λπ (their Lemma on
Θₙ).  Simple disjoint reduction graphs are exactly what the residual
tracking below needs.

Sanity checks done by hand:
- the head residual x = μz. m2 x (m3 x z z)(m3 x z z) *holds* in the
  intended "selector" semantics: the two copies of m3 x z z are created
  syntactically equal, so (A) fires regardless of any convertibility test;
- the dangerous diagonal bridges DB2/DB3 (whose validity would imply
  inconsistency) *fail* in the intended semantics: μz.m3 x z z and
  μy.μz.m3 x y z are both m3-stuck and never provably equal, exactly as
  needed — note they have the same infinite tree unfolding, so the target
  theory must not be Böhm-tree-extensional, which is consistent with λβη
  keeping distinct fixpoint nestings apart.

## 2. Why n ≤ 2 dies and n = 3 escapes: selector-head separation

Run the same reduction for the order-2 chain: M1 := λxyz.x forces the
single remaining head m to satisfy *both* selector equations
m x y y = x and m x x y = y — a Mal'cev operator, known inconsistent.

In the Jacopini–Kuper machinery the failure shows up concretely.  The
proof-substitutability witness H is extracted from the *superposition* of
two labelled reduction paths ending in a common reduct; each labelled
residual position of the oracle must be replaced according to the equation
instance it descends from.  With two selector equations on the *same* head,
a residual Ψ U V W can be attributed to pattern (x,y,y) by one path
(replacement: U) and to pattern (x,x,y) by the other (replacement: W).
The fixpoint constructions of the Plotkin–Simpson inconsistency proof
manufacture exactly such doubly-attributed positions, and the single term H
cannot realize both policies: the extraction breaks.  (Carraro–Salibra's
multi-equation proof contains the matching counter-move for *their* vector:
a lemma excluding cross-attributions via disjointness of reduction graphs
and non-convertibility in the base — their "l ∈ {4,5,9}" argument.  For a
shared-head selector pair no such exclusion is available.)

For n = 3 the two selector patterns sit on *different* heads, with the
bridge (C) — which never selects, it only renames stuckness — as a buffer.
Cross-attribution between equations with different heads is excluded for
free.  The only residual ambiguity is (A)-vs-(C) on head m2, and there it
is *coherent* rather than conflicting, provided the earlier equations are
already in the base theory: an m2-residual Ψ₂ U V W doubly usable by (A)
(V, W co-descendants) and by (C) (U =_base V) has U = V = W modulo the
base, and then the two replacement values agree:

    m3 U W W  =_base  m3 U U U  =_(B)  U.

This is the precise point where the staging below is forced and where the
base equation (B) does real work.

## 3. The staged architecture

Mirror the λπ → λπφ two-stage structure, with three stages:

- **Stage 1.**  T₁ := λβη + (B).  Present T₁ by a conditional reduction
      Ψ₃ M N P → P   when  M =_{T₁} N   (Ψ₃ ∈ 𝒢_β(m3))
  and prove confluence + factorization (βη before the rule), following
  their λπ development (π-rule: Ψ M N → Ω when M =_{λπ} N, Theorem
  betapil-confluent and lem:factorization).
- **Stage 2.**  T₂ := T₁ + (C) by Jacopini–Kuper over T₁ with
  P := λxy.m2 x x y (unsolvable), Q := λxy.m3 x y y.  Operational
  definiteness is free by the Genericity Lemma (P unsolvable; genericity
  does not care that Q is also unsolvable).  Single equation, single
  pattern on head m2; m3-heads belong to the base ⇒ no labelled
  ambiguity.
- **Stage 3.**  T₃ := T₂ + (A) by Jacopini–Kuper over T₂ with
  P := λxy.m2 x y y, Q := K.  The only ambiguity is labelled-(A) versus
  base-(C) firings on m2-residuals, resolved by the base as in §2
  (their analogue: the (Ω)ⁿ replacement justified by N =_{λπ} Ω).

T₃ consistent ⇒ chain consistent ⇒ order-incompleteness, with the
unorderability of every model already mechanized.

## 4. Milestones and risks

1. **(Keystone) Stage-1 confluence.**  The rule returns an *argument*
   (selector) where their π returns the closed constant Ω.  β itself
   returns substituted arguments, so parallel-moves machinery does not
   obviously break, but this is genuinely beyond their printed result and
   is where the program most plausibly fails.  A failure analysis would
   itself be valuable: if selector-conditional theories are inherently
   non-confluent in a way that breaks every J–K-style base, that is
   evidence (and lemma material) for the *inconsistency* direction.
2. **Factorization** (βη-postponement w.r.t. the conditional rule) for
   each stage; template: their lem:factorization.
3. **Full bookkeeping of the staged J–K extraction**: labelled residual
   shapes for partial applications (λy.Ψ₂ M y y, Ψ₂ M N N', fired
   residuals), superposition, and the coherence argument of §2 at the
   rigor level of their lem:proof-subst / lem:proof-rep-2.

Due diligence: Carraro–Salibra's own order-incompleteness section (§ "On
the order-incompleteness of λ-calculus") reaches "every ordered model has
infinitely many connected components, each containing at most one
βη-normal form" and stops; the chain equations are not attempted there.
The repo's prior ATP work is consistent with this plan: the first-order
skeleton of the chain is robustly satisfiable, and a derived lower chain
(which would kill the plan instantly) is excluded by the strictness of the
n-permutability hierarchy — a pure-term reduction of the order-3 chain to
a Mal'cev or order-2 system would make every 4-permutable variety
3-permutable, which is false.

## 5. If instead one wants inconsistency

The same analysis says where to look: show that the cross-pattern
ambiguity of §2 can be *forced through the bridge*, i.e. exhibit fixpoint
terms whose two reduction histories attribute an m2-residual to (A) and to
(C) in a way that the base-(B) coherence cannot repair — for instance by
making the required equality m3 U U U = U itself depend circularly on the
disputed position.  This is a sharper target than the diagonal bridges
DB2/DB3 of `Inconsistency_N3_Nested.v`, because it lives inside a concrete
proof-transformation invariant rather than in the free-floating equational
theory.
