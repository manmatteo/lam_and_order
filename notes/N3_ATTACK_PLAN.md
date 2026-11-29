# A staged Jacopini–Kuper attack on order-incompleteness (n = 3)

*12 June 2026.  Status: research program with verified scaffolding, not a
solution.  The keystone (Stage 1 confluence) is open.*

*Revision, same day: the validation gate (§6) passed and the architecture
was sharpened by three independent checks — the true Mal'cev failure mode
is nested-residual policy asymmetry (§6.1); an η-critical pair forces the
whole development into λβ rather than λβη (§6.2); a circular-join analysis
forces (B) and (C) into the rewriting layer and (A) alone into the
Jacopini–Kuper layer (§6.3).  The architecture of §3 is superseded by
§6.4.*

*REFUTATION (29 November 2026, see §12 and `notes/REVIEW_2026-11-29.md`):
the `ChainFromSelectors` instantiation `M1 := λxyz.x` yields
`(A) m2 x y y = x`, `(C) m2 x x y = m3 x y y`, `(B) m3 x x y = y`, which is
**literally the order-2 Hagemann–Mitschke chain** (3-permutability) on
`(m2, m3)`.  Therefore `T3 = λβ + (A)+(B)+(C)` is **INCONSISTENT** (and the
"open" target `d3 x = x` of §§9–11 is provable), now machine-checked in
`theories/SelectorTheoryDerivations.v` (`T3_inconsistent`) and soundly in
`theories/HM_Mu_Results.v` (`hm2_inconsistent`).*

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

## 6. Validation and sharpening (second pass)

### 6.1 The true Jacopini–Kuper failure mode at n ≤ 2

Replaying proof-substitutability against the Mal'cev pair shows that
*single* cross-attributed positions never break it: in pure λβ(η) a
residual Ψ U V W attributable to both selector patterns forces
U =. V =. W, so the two candidate replacement *values* are convertible and
any one of them works.  Since substitutability must fail (otherwise J–K
would prove Mal'cev consistent), the failure is elsewhere: it is the
**replacement-policy asymmetry on nested residuals**.  The (x,y,y)-reading
keeps the position-1 subtree and discards positions 2,3; the
(x,x,y)-reading keeps position 3.  The kept and discarded subtrees carry
their own labelled residuals (the Plotkin–Simpson fixpoint terms nest
m-redexes inside m-redex arguments), and the extracted witness H must
commit to *one* labelled subtree per position; the P/Q-flip then places
contradictory demands on a single slot.  Two keep-policies on one head is
fatal.  One policy per head is harmless: the policy is positionally
determined for every instance.

Consequence for the plan: stages must be single-equation, so that every
labelled head has exactly one keep-policy.  The staged plan satisfies
this by construction; interactions with *other* chain equations occur only
as unlabelled base-rule firings, whose coherence is an equality in the
base theory (m3 U U U = U via base-(B)), not a slot conflict.  This is the
sharp, validated form of the selector-head separation argument of §2.

### 6.2 An η-critical pair: the development must live in λβ

If (B) is a rewrite rule  Ψ₃ M N P → P  (M ≈ N), then
λx.Ψ₃ M N x  reduces to I by the rule but to the stuck partial
application Ψ₃ M N by η: no common reduct, η-confluence fails.  (The
λπ-precedent dodges this only because π's condition involves the last
argument, so the bound variable blocks the rule.)  Remedy: build
everything over **λβ**.  Genericity, the unorderability zigzag, the chain
itself, and Selinger's problem statement are all η-free; the J–K
infrastructure (operational definiteness via the λβ Genericity Lemma,
factorization, confluence) must simply be set up in its β-versions.

### 6.3 Circular joins: (A) cannot be a rewrite rule

Making all three equations rules creates the overlap on Ψ₂ M N P with
M ≈ N ≈ P: the (A)-rule yields M, the (C)-rule yields m3 M P P → P, and
joinability of M with P is precisely confluence applied to an ≈-pair —
circular.  By contrast B-alone and C-alone have only trivial overlaps
(same rule, same condition, same result), and B/C have disjoint heads.
So the rewriting layer can carry exactly (B) and (C), and (A) must be
handled at the Jacopini–Kuper layer.  This reproduces, for a structural
reason, the λπ/λπφ division of labor (π in rewriting, φ in J–K).

### 6.4 Revised architecture

- **Stage R (rewriting).**  T₂ := λβ + the conditional rules
      Ψ₃ M N P → P          when M ≈ N      (B-rule, heads in 𝒢_β(m3))
      Ψ₂ M N P → m3 M P P   when M ≈ N      (C-rule, heads in 𝒢_β(m2))
  Confluence by conditional parallel reduction, with the condition treated
  as an oracle equivalence ≈ that is substitutive and reduction-closed,
  then closed off by a least-fixpoint stratification (T₀ := λβ,
  T_{k+1} := conversion of β ∪ rules(T_k)).  Structural points in favor:
  the cycle 𝒢_β of a zero-term contains no abstraction, so β never
  overlaps the rule spine; rules fired inside discarded arguments are
  absorbed by reduction-closure of ≈; duplication in the C-rule result is
  β-style; B-B and C-C overlaps are trivial; B-C overlaps do not exist.
  Consistency of T₂ is then free: K and K* are rule-normal, so
  K =_{T₂} K* would contradict confluence.
- **Stage J (Jacopini–Kuper).**  T₃ := T₂ + (A), with
  P := λxy.m2 x y y (unsolvable), Q := K.  Single equation, single
  keep-policy (position 1).  Operational definiteness: λβ Genericity.
  Substitutability: the λπφ template, with one new case — a labelled
  (A)-residual fired by the base C-rule, whose replacement coherence is
  the base equality m3 U W W =_{T₂} m3 U U U =_{T₂} U, available
  because U ≈ V (firing condition) and V =. W (co-descendants) put all
  three arguments in one base-class.  Non-circular: both equalities are
  already derived at firing time.

T₃ consistent ⇒ the chain is consistent with λβ (ChainFromSelectors.v)
⇒ order-incompleteness, with unorderability of every model mechanized
(HMUnorderable.v).

### 6.5 Revised milestone list

1. Stage R confluence, written airtight (conditional parallel reduction
   with oracle ≈; fixpoint bookkeeping; β-factorization).
   **STATUS: drafted in full in `paper/stage-r-consistency.tex`**
   (parametric confluence by a Takahashi complete-development argument;
   stratified fixpoint theory T₂; consistency of T₂ = λβ + (B) + (C);
   non-derivability of (A) in T₂.  β-factorization is not needed for
   Stage R itself; it remains on the list for Stage J.)
2. λβ-versions of the J–K infrastructure (their proofs use βη throughout;
   genericity and Böhm-separation of K, K* hold already in λβ).
3. Stage J at the rigor of their lem:proof-subst, including the
   fired-residual coherence case and the nested-residual single-policy
   bookkeeping of §6.1.
4. Full-rigor write-up of the Mal'cev failure (§6.1) — both as the
   validation appendix and as a result of independent interest: it
   delimits exactly which equation systems the J–K method can ever prove
   consistent.

## 11. Diagnosis of the circling: one yes/no, not an independence

Meta-observation (correct): every route -- Polin, Stage R confluence,
Jacopini-Kuper, the copy-congruence derivations -- drains back to one
diagonal lemma, d3 = x, i.e. DB3, i.e. mu y mu z. m3 x y z = x, the same
wall as the long-Admitted diagonal_n3.

CORRECTION to an earlier loose claim: d3 = x is NOT "independent".  By
collapse_iff_d3 (SelectorTheoryDerivations.v),

    (forall x. d3 x = x)  <->  (forall x y. x = y),

so the universal statement is LOGICALLY EQUIVALENT to inconsistency.  It
is therefore provable iff the chain (T3) is inconsistent, and in every
consistent model it is uniformly false.  There is no consistent theory
with both a validating and a refuting model of the universal statement:
the refuting side IS consistency, the validating side IS collapse.  (Only
a single instance d3 a = a for a fixed a could vary across models of a
consistent theory; that instance is not the load-bearing statement.)

So the situation is a single open yes/no:

- T3 inconsistent  => d3 = x derivable; we are missing the derivation.
- T3 consistent    => d3 = x underivable and false in the term model.

Why it resists, precisely:

- d3 = x is a fixpoint-UNIQUENESS statement: x is a fixpoint of
  g(w) = m3 x w w (since m3 x x x = x by (B)), d3 the canonical nested
  mu-fixpoint; d3 = x asks them to coincide.  Nothing in pure lambda-beta
  orders fixpoints, so coincidence is not forced syntactically -- which is
  why no reformulation has produced a derivation.

- The A/C critical pair that breaks confluence (M, P must share a reduct
  whenever M ~ N ~ P) is the SAME phenomenon as d3 =/= x.  Non-confluence
  here is benign -- the model has room.  Profile of Klop's surjective
  pairing: a CONSISTENT lambda-theory whose reduction is not
  Church-Rosser, for the same non-left-linear reason.

Reconciling with HMUnorderable.v: that result kills ORDERED models, not
all models.  A consistent T3 automatically has its term model (order-
free).  Hence "build a model", "prove T3 consistent", and "show d3 = x
underivable" are literally ONE task.  The unorderability does not make it
impossible; it removes every standard (ordered) construction, which is why
it is hard and open.

Honest assessment of direction: evidence (algebraic skeleton robustly
satisfiable; mu doing the essential work; benign non-confluence) leans
WEAKLY toward consistency, i.e. d3 = x false/underivable, settled only by
an order-free term-model argument (Klop-style, strictly harder than
surjective pairing, which has ordered models).  But "weakly": CL is
inconsistent at the analogous small case, and the total absence of any
constructible model is itself evidence for inconsistency.  Genuinely
open; this repo does not settle it.

## 10. The confluence route cannot reach the full chain (verified-diamond pass)

After machine-verifying the Stage R diamond (theories/StageR_Par.v,
axiom-free), a strategic check shows the confluence route is a dead end
for order-incompleteness, for a reason independent of the Stage J
refutation:

**The (A)/(C) critical pair is irreconcilable.**  Treat (A) as a rewrite
rule m2 M N P -> M when N ~ P.  On the redex m2 M N P with M ~ N ~ P both
(A) and (C) fire:

    m2 M N P --(A)-->  M
    m2 M N P --(C)-->  m3 M P P --(B, M~P)--> P

Confluence requires M and P to have a COMMON REDUCT.  But M, P are
arbitrary terms that are only ~-convertible; they have a common reduct
solely by confluence itself.  In the verified diamond this is a
par_A/par_C case whose witness cannot be constructed -- not a gap in the
proof but a genuine obstruction.  Conditions cannot separate the overlap
(both rules need the same m2-head and their guards can hold together),
and priority/ordering would break the equational reading.

Combined with Section 7 (Jacopini-Kuper cannot add a second selector),
**both** ways of incorporating (A) into the confluent/J-K framework are
closed.  Stage R handles only (B),(C) -- precisely the part that is not
the difficulty.  Consequence: completing the Stage R formalization
(stratified oracle + concrete zero-terms) would yield a genuine verified
theorem (consistency of (B),(C) for the specific unsolvables Theta3,
Theta4) but would NOT prove order-incompleteness.

Net position after the whole investigation:
- Semantic models: impossible (HMUnorderable.v -- every model order-free).
- Confluent conditional rewriting: reaches (B),(C); cannot add (A).
- Jacopini-Kuper: can add one selector; cannot add two.
- The entire remaining difficulty is the single equation d3 = x
  (collapse_iff_d3, SelectorTheoryDerivations.v), equivalently whether
  the two fixpoints of w |-> m3 x w w can be separated after one is
  pinned to x.  This is the open crux and is not addressed by any route
  tried here.

The verified diamond remains a correct, reusable confluence result; it
just does not bear on the open problem.  Order-incompleteness for n=3
stays open, now with a fully mapped obstruction.

## 7. REFUTATION OF STAGE J (third pass, same day): the copy-observation no-go

Stage J as architected is impossible.  Operational definiteness of
P := λxy.m2 x y y w.r.t. Q := K **fails over T₂**, by an explicit
counterexample:

    F := λp. m3 (p K K*) (m2 K K* K*) I

F P ↠β m3 (m2 K K* K*) (m2 K K* K*) I, and the (B)-rule fires by
*reflexivity of its condition on literal copies*, yielding I; whereas
F Q ↠β m3 K (m2 K K* K*) I, where the condition K ≈ m2 K K* K* is
refutable by the Stage R confluence theorem (the right side is forever
m2-headed).  So F P =_{T₂} I but F Q ≠_{T₂} I, against operational
definiteness with N := I.

The mechanism is fundamental, not an artifact of the conditioned rules:
the pure scheme m3 x x y = y already fires on literal copies, so **any
base containing one selector scheme allows contexts to observe the
syntactic identity of any further unsolvable by planting a copy of its
residual**.  The symmetric order (add (A) first over λβ — which works,
being the φ-analogue — then (B)) fails the same way:
F := λp. m2 I (p X Y) (m3 X X Y) observes P_B := λxy.m3 x x y over
λβ + (A).

**No-go.**  The Jacopini–Kuper method (in its operational-definiteness
formulation) can add at most one selector scheme over a selector-free
base; the chain needs two.  Selector schemes are equality tests, and two
equality tests observe each other's unsolvables.  This retroactively
explains the design of λπ/λπφ: a conditional rule is J–K-compatible only
if its *result is unobservable* (their π returns the unsolvable Ω);
selector results are maximally observable.

What survives, and what changes:

- The Stage R theorem stands: T₂ = λβ + (B) + (C) is consistent, with a
  confluent presentation.  Its role changes from "base for Stage J" to
  (i) evidence that the two-thirds fragment is tame and (ii) the source
  of the refutation tool (K ≉_{T₂} m2 K K* K*).
- T₃ = T₂ + (A) is *not* shown inconsistent by the counterexample —
  observation is not contradiction.  The problem is open again, with the
  obstruction map sharpened: semantic models are dead (HMUnorderable.v),
  and the only published syntactic technology is provably dead beyond
  one selector.
- New keystone, consistency direction: the raw syntactic system
  {β, m2 M N N → M, m3 M M P → P, m2 M M P → m3 M P P} — non-left-linear
  (Klop zone).  Its algebraic critical pairs all join through
  m2 M M M → M; the open question is β-interaction.  Confluence may fail
  à la Klop, but consistency does not require confluence; candidate
  tools: CR modulo, decreasing diagrams on marked systems, or direct
  normal-form separation invariants.
- New weapon, inconsistency direction: copy-observation.  The chain
  schemes let terms test equality-with-a-copy; a derivation that routes
  one term through two observation channels with conflicting outcomes
  would collapse the theory.  This is sharper than the diagonal-bridge
  targets and should be searched systematically (also mechanically, by
  ATP, over the syntactic rules).

## 9. Fourth pass: copy-congruence derivations — half the wall is down

The copy-observation phenomenon of §7, run through *congruence* (a
λ-theory replaces convertible subterms), is a derivation engine inside
T₃ = λβ + (A) + (B) + (C).  Mechanized in
`theories/SelectorTheoryDerivations.v` (hypothesis-only, compiles):

- d₂ := μy.μz.m2 x y z **= x**.  Unfolding gives m2 x (W₀W₀)(W₁W₁) with
  both arguments β-convertible to d₂; congruence merges the copies; (A)
  fires.  Hence DB2 holds in T₃ (both sides equal x).
- μz.m2 x x z **= x** (substituting d₂ = x under the outer unfold, ξ).
- μz.m3 x z z **= x** (by (C) pointwise) — the left half of DB3, the
  previously unreachable target, *derived*.

Consequently the repo's biconditional (inconsistency ⟺ DB2 ∧ DB3)
specializes in T₃ to a single equation:

    T₃ inconsistent  ⟺  T₃ ⊢ d₃ = x,   where d₃ := μy.μz.m3 x y z.

(If d₃ = x then x = μz.m3 x x z = μz.z by (B) + ξ: total collapse.)
The protecting asymmetry is exactly the Hagemann–Mitschke pattern
alternation: double-μ manufactures convertible copies in argument
positions 2,3, which (A) consumes (hence d₂ died) but (B) — needing
positions 1,2, where position 1 holds the free x — does not.  Note
d₃ = m3 x d₃ d₃ = m2 x x d₃: the same regular tree as the *pinned*
fixpoint μz.m3 x z z = x, so T₃-consistency requires separating two
fixpoints of one map after one of them has been forced equal to x.

Strategic consequence — both outcomes of the single remaining question
are decisive:

- d₃ = x derivable ⟹ T₃ inconsistent ⟹ the selector instantiation
  dies (the abstract chain stays open: these derivations use M1 := proj
  essentially — the abstract analogues only reach fixpoint equations
  like d₂ = M1 x x d₂), and copy-congruence becomes the candidate
  engine for a general inconsistency proof.
- d₃ ≠ x, i.e. T₃ consistent ⟹ the chain is consistent ⟹
  order-incompleteness is resolved positively.

The battlefield for d₃: the three-rule conditioned rewriting system
(now with fire-(A)), whose single hard critical pair is the §6.3
circular join — m2 U V W with U ≈ V ≈ W reduces to both U and W, and
joining them is fixpoint-uniqueness for w ↦ m3 x w w, i.e. essentially
d₃ = x again.  Everything funnels into this one point.

## 8'. If instead one wants inconsistency (superseded in part by §7 and §9)

The same analysis says where to look: show that the cross-pattern
ambiguity of §2 can be *forced through the bridge*, i.e. exhibit fixpoint
terms whose two reduction histories attribute an m2-residual to (A) and to
(C) in a way that the base-(B) coherence cannot repair — for instance by
making the required equality m3 U U U = U itself depend circularly on the
disputed position.  This is a sharper target than the diagonal bridges
DB2/DB3 of `Inconsistency_N3_Nested.v`, because it lives inside a concrete
proof-transformation invariant rather than in the free-floating equational
theory.

## 12. Resolution of `T3` (29 November 2026): `T3` is order 2, hence INCONSISTENT

The open yes/no of §11 is settled **negatively** for `T3`:

- Choosing `M1 := λxyz.x` in the order-3 chain produced `(A) m2 x y y = x`,
  `(C) m2 x x y = m3 x y y`, `(B) m3 x x y = y` — which is literally
  `EquationSet 2` (3-permutability) on `(m2, m3)`.
- Applying the order-2 Diagonal Lemma (proved from `mu_def` alone via Bekić's
  mutual fixpoint, without any `mutual_fixpoint` axiom) to
  `f(y, z) := m3 x y z` yields `mu z. m3 x z z = d3 x`, which combines with
  `star_m3` (`mu z. m3 x z z = x`) to prove `d3 x = x`, collapsing `T3`.
- Machine-checked axiom-free in `theories/SelectorTheoryDerivations.v`
  (`d3_eq`, `T3_inconsistent`) and over the sound internal `(S, K, Y, Y_ext)`
  interface in `theories/HM_Mu_Results.v` (`hm2_inconsistent`,
  `selector_T3_d3_equals_x`).

The Stage R confluence and consistency theorem for `T2 = λβ + (B)+(C)`
(`theories/StageR_Par.v`) remains valid, but represents two thirds of the
*order-2* chain.  For a genuinely 4-permutable single-selector reduction
(self-dual `(1)+(2)+(E)`), its Jacopini–Kuper proof-substitutability
counterexample, and new order-3 results, see `notes/REVIEW_2026-11-29.md`.
