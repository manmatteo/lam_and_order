# Vampire Summary for the n=3 Search

This note summarizes what the recent first-order ATP experiments with Vampire
actually established about the `n=3` problem.

## 1. Core n=3 equation-set axioms are consistent

File:
- `atp/n3_core_axioms.p`

Vampire returns `Satisfiable`. This is just the expected sanity check: the bare
equational core

- `m1(x,y,y) = x`
- `m1(x,x,y) = m2(x,y,y)`
- `m2(x,x,y) = m3(x,y,y)`
- `m3(x,x,y) = y`

does not by itself force inconsistency.

## 2. The local nested helper lemmas are not consequences of the core axioms

Files:
- `atp/n3_nested_helper_1.p`
- `atp/n3_nested_helper_2.p`
- `atp/n3_nested_helper_2_simplified.p`

All three are `CounterSatisfiable`.

Interpretation:
- The hoped-for local bridge equations involving nested `m2`/`m3` terms are not
  derivable from the order-3 equations alone.
- So the n=3 breakthrough is not going to come from one isolated equational
  identity of the form
  `m1(m2(...),m2(...),...) = ...` or `m2(...,m3(...),...) = ...`.

## 3. The first bridge `A = B` *is* provable from the closed nested witness equations

Files:
- `atp/n3_nested_witness_ab.p`
- `atp/n3_nested_witness_ab_normalized.p`

Both are `Theorem`.

Vampire normalizes the witness equations to the same diagonal term:

- `A = f(m2(A,B,B), m2(A,B,B))`
- `B = f(m2(A,B,B), m2(A,B,B))`

Therefore `A = B` follows automatically.

This is the most important positive result so far: the nested witness system is
not useless. It really does buy the first bridge.

## 4. The second bridge remains open even after adding `A = B`

File:
- `atp/n3_nested_witness_ac_given_ab.p`

This benchmark is `CounterSatisfiable`.

After saturation, Vampire reduces the situation to:

- `B = f(B,B)`
- `C = f(C,C)`
- `B != C`

So the witness-level failure of the second bridge is exactly the failure of
uniqueness for diagonal fixed points of `f`.

## 5. Reduced obstruction: diagonal fixed-point non-uniqueness

Files:
- `atp/n3_second_bridge_reduced.p`
- `atp/n3_second_bridge_with_diag_idempotence.p`
- `atp/n3_second_bridge_with_diag_uniqueness.p`

Results:
- reduced problem: `CounterSatisfiable`
- + diagonal idempotence: `CounterSatisfiable`
- + diagonal uniqueness: `Theorem`

Interpretation:
- idempotence of the diagonal image is not enough
- full uniqueness of diagonal fixed points is enough

This isolates the true ATP bottleneck very cleanly.

## 6. Ladder of surrogate axioms

Files:
- `atp/n3_second_bridge_with_diag_invariance.p`
- `atp/n3_second_bridge_with_diag_injectivity.p`
- `atp/n3_second_bridge_with_diag_left_selector.p`
- `atp/n3_second_bridge_with_diag_right_selector.p`
- `atp/n3_second_bridge_with_diag_biselect.p`

Results:
- diagonal invariance: `CounterSatisfiable`
- diagonal injectivity: `CounterSatisfiable`
- left selector on diagonal fixed points: `CounterSatisfiable`
- right selector on diagonal fixed points: `CounterSatisfiable`
- both selectors together: `Theorem`

The first successful rung is therefore not invariance, injectivity, or a
one-sided bridge principle. The first successful rung is a *two-sided selector*
principle:

- if `X` and `Y` are diagonal fixed points, then `f(X,Y) = X`
- if `X` and `Y` are diagonal fixed points, then `f(X,Y) = Y`

Together these force `X = Y`.

This is more structured than raw uniqueness, but morally it plays the same role:
it eliminates the freedom for multiple diagonal fixed points.

## 7. Trying harder on `C` terms did not help

Files:
- `atp/n3_alt_c_residual_right_given_ab.p`
- `atp/n3_alt_c_residual_left_given_ab.p`
- `atp/n3_alt_c_nested_h_m3_given_ab.p`
- `atp/n3_alt_c_t3_diag_given_ab.p`
- `atp/n3_alt_c_t3_residual_given_ab.p`
- `atp/n3_alt_c_s3_diag_given_ab.p`
- `atp/n3_alt_c_mix_bs_given_ab.p`

All are `CounterSatisfiable`.

These cover three natural families:

1. residual-style `C` terms using `m3(A,z,z)`
2. more nested `H`-stage bodies where `m3` itself gets a compound argument
3. nonlocal self-referential witnesses inspired by the `T3` and `S3`
   constructions in `theories/Inconsistency_N3_Nested.v`

None of them forced the second bridge in the current first-order abstraction.

## 8. Best current interpretation

The ATP experiments consistently support the following decomposition:

1. `A = B` is *not* the hard part.
2. The obstruction is concentrated in the passage from `B` to `C`.
3. Smarter local or mildly nonlocal `C` terms do not resolve that obstruction.
4. The missing ingredient is likely some semantic principle about `mu` / fixed
   points that is lost in the first-order witness abstraction, or else a proof
   that keeps more relational structure instead of collapsing both sides to
   standalone diagonal fixed-point equations.

## 9. Practical conclusion

The next useful ATP direction is probably **not** more blind search over `C`
bodies. The next useful direction is:

1. propose semantically motivated `mu`-surrogate principles weaker than full
   fixed-point uniqueness,
2. encode them first-order,
3. test whether they kill the second-bridge countermodel.

That will tell us what kind of semantic ingredient the equational core is
missing.

## 10. Hard nested post-bridge frontier still fails first-orderly

We then strengthened the schema search in three ways:

1. require asymmetric pair witnesses instead of only diagonal `f(t,t)` shapes,
2. require nested cross-stage structure on both sides after substituting `A=B`,
3. reject pair systems that look structurally separable at the post-bridge level.

This produced a genuinely harder exported family under
- [atp/generated_coupling_hard](../atp/generated_coupling_hard)

Representative example:
- [atp/generated_coupling_hard/coupled_10000.p](../atp/generated_coupling_hard/coupled_10000.p)

with post-bridge equations

- `b = f(m2(b,c,m3(c,b,c)), m2(b,m3(b,c,c),b))`
- `c = f(m2(b,m3(c,b,c),b), m2(b,m3(c,b,b),c))`

So these are no longer shallow `m2/m3` permutations. They are depth-3 mixed
recursive systems with nested cross-stage subterms on both sides.

Even so, Vampire still returns `CounterSatisfiable` on the screened hard batch.

Interpretation:

1. the obstruction is not limited to diagonal self-map collapse,
2. it also survives a wider family of nested, asymmetric, structurally coupled
   first-order witness systems,
3. so merely increasing combinatorial witness complexity inside the same
   first-order abstraction still does not force the second bridge.

## 11. Third-tier ultra-hard frontier also remains counter-satisfiable

We then strengthened the filter again and kept only candidates where every one
of the four post-bridge witness sides contains both stage symbols `M[2]` and
`M[3]`, not merely somewhere in the pair.

These were exported under
- [atp/generated_coupling_ultra_hard](../atp/generated_coupling_ultra_hard)

Representative example:
- [atp/generated_coupling_ultra_hard/coupled_10.p](../atp/generated_coupling_ultra_hard/coupled_10.p)

with

- `b = f(m2(b,c,m3(b,c,b)), m2(b,c,m3(b,c,c)))`
- `c = f(m2(b,c,m3(b,c,b)), m2(b,m3(c,b,c),b))`

On the screened sample, Vampire again returns `CounterSatisfiable`.

So even this stricter third-tier frontier still does not break the first-order
countermodel phenomenon.

## 12. Focused right-component ladder for `coupled_10`

We then isolated the right-component bottleneck from the representative
ultra-hard witness `coupled_10`.

Files:
- [atp/n3_coupled10_right_component.p](../atp/n3_coupled10_right_component.p)
- [atp/n3_coupled10_right_inner_b_fixed.p](../atp/n3_coupled10_right_inner_b_fixed.p)
- [atp/n3_coupled10_right_inner_c_fixed.p](../atp/n3_coupled10_right_inner_c_fixed.p)
- [atp/n3_coupled10_right_component_with_inner_fixed.p](../atp/n3_coupled10_right_component_with_inner_fixed.p)

Results:
- raw right-component equality: `CounterSatisfiable`
- `m3(b,c,c)=b`: `CounterSatisfiable`
- `m3(c,b,c)=c`: `CounterSatisfiable`
- right-component equality + both inner fixed-point assumptions: `Theorem`

Interpretation:

1. the right-component obstruction does not reduce to either inner collapse on
   its own,
2. but the conjunction of the two inner collapses is already enough to force
   the right-component bridge,
3. so this gives a cleaner candidate for the missing local principle than the
   earlier global uniqueness surrogates.

We then filled in the intermediate ladder between the raw right-component goal
and the full conjunction.

Files:
- [atp/n3_coupled10_right_component_with_inner_b_fixed.p](../atp/n3_coupled10_right_component_with_inner_b_fixed.p)
- [atp/n3_coupled10_right_component_with_inner_c_fixed.p](../atp/n3_coupled10_right_component_with_inner_c_fixed.p)
- [atp/n3_coupled10_right_component_with_inner_agreement.p](../atp/n3_coupled10_right_component_with_inner_agreement.p)

All three are `CounterSatisfiable`.

So the local sufficient-strength ladder currently looks like this:

1. raw right-component equality: too weak,
2. either one-sided inner collapse alone: still too weak,
3. mere agreement of the two inner `m3` terms: still too weak,
4. both inner collapses together: sufficient.

## 13. Model-search separation on the `coupled_10` bottleneck

We then switched from proof search to satisfiability search on the same raw
`coupled_10` post-bridge system.

Files:
- [atp/n3_coupled10_model_neg_inner_pair.p](../atp/n3_coupled10_model_neg_inner_pair.p)
- [atp/n3_coupled10_model_neg_inner_b_fixed.p](../atp/n3_coupled10_model_neg_inner_b_fixed.p)
- [atp/n3_coupled10_model_neg_inner_c_fixed.p](../atp/n3_coupled10_model_neg_inner_c_fixed.p)
- [atp/n3_coupled10_model_neg_right_component.p](../atp/n3_coupled10_model_neg_right_component.p)

Results:
- raw bottleneck + `m3(b,c,c) != b`: `Satisfiable`
- raw bottleneck + `m3(c,b,c) != c`: `Satisfiable`
- raw bottleneck + `~((m3(b,c,c)=b) & (m3(c,b,c)=c))`: `Satisfiable`
- raw bottleneck + negated right-component equality: `Satisfiable`

Interpretation:

1. the raw `coupled_10` post-bridge system does not force either one-sided inner
   collapse,
2. it does not even force the conjunction of the two inner collapses,
3. more strongly, it does not force the right-component equality itself,
4. so at the local first-order bottleneck level we now have genuine
   model-based separation evidence, not just failed derivations.

This is the first clean ATP confirmation of the user's current strategy: a
specific local trigger can fail in a model of the raw bottleneck abstraction,
and even the bottleneck equality itself can fail there.

This is a useful sharpening: the missing local principle is not just a weak
symmetry or a one-sided fixed-point law.

## 14. The same endpoint-separation pattern persists across the other ultra-hard samples

We then compared the same model-search strategy on three other ultra-hard
representatives by negating the natural endpoint component equality in each
post-bridge pair system.

Files:
- [atp/n3_coupled100_model_neg_endpoint_component.p](../atp/n3_coupled100_model_neg_endpoint_component.p)
- [atp/n3_coupled10000_model_neg_endpoint_component.p](../atp/n3_coupled10000_model_neg_endpoint_component.p)
- [atp/n3_coupled10001_model_neg_endpoint_component.p](../atp/n3_coupled10001_model_neg_endpoint_component.p)

Results:
- `coupled_100` + negated endpoint equality: `Satisfiable`
- `coupled_10000` + negated endpoint equality: `Satisfiable`
- `coupled_10001` + negated endpoint equality: `Satisfiable`

Here the negated endpoint equalities are, respectively:

- `m2(b,c,m3(b,c,c)) != m2(b,m3(c,b,b),c)`
- `m2(b,c,m3(c,b,c)) != m2(b,m3(c,b,b),c)`
- `m2(b,c,m3(c,b,c)) != m2(b,m3(c,b,c),c)`

Interpretation:

1. the `coupled_10` model-separation phenomenon is not an isolated artifact of a
   single representative,
2. in all currently tested ultra-hard samples, the most natural residual
   endpoint equality can still fail in a model of the raw post-bridge system,
3. so the first-order obstruction map is now better read as a recurring family
   of local separations, not a one-off bottleneck shape.

This does not yet identify a uniform global trigger, but it does strengthen the
case for a broader model-search separation program on the ultra-hard frontier.

## 15. One-sided and paired inner-collapse negations also stay satisfiable on the remaining ultra-hard samples

We then pushed the comparison one step further and tested weaker local trigger
negations, analogous to the `coupled_10` inner-collapse ladder, on the other
ultra-hard representatives.

Files:
- [atp/n3_coupled100_model_neg_inner_left_c_fixed.p](../atp/n3_coupled100_model_neg_inner_left_c_fixed.p)
- [atp/n3_coupled100_model_neg_inner_right_c_fixed.p](../atp/n3_coupled100_model_neg_inner_right_c_fixed.p)
- [atp/n3_coupled100_model_neg_inner_pair_c_fixed.p](../atp/n3_coupled100_model_neg_inner_pair_c_fixed.p)
- [atp/n3_coupled10000_model_neg_inner_left_c_fixed.p](../atp/n3_coupled10000_model_neg_inner_left_c_fixed.p)
- [atp/n3_coupled10000_model_neg_inner_right_c_fixed.p](../atp/n3_coupled10000_model_neg_inner_right_c_fixed.p)
- [atp/n3_coupled10000_model_neg_inner_pair_c_fixed.p](../atp/n3_coupled10000_model_neg_inner_pair_c_fixed.p)
- [atp/n3_coupled10001_model_neg_inner_c_fixed.p](../atp/n3_coupled10001_model_neg_inner_c_fixed.p)

Results:
- `coupled_100` + `m3(b,c,c) != c`: `Satisfiable`
- `coupled_100` + `m3(c,b,b) != c`: `Satisfiable`
- `coupled_100` + `~((m3(b,c,c)=c) & (m3(c,b,b)=c))`: `Satisfiable`
- `coupled_10000` + `m3(c,b,c) != c`: `Satisfiable`
- `coupled_10000` + `m3(c,b,b) != c`: `Satisfiable`
- `coupled_10000` + `~((m3(c,b,c)=c) & (m3(c,b,b)=c))`: `Satisfiable`
- `coupled_10001` + `m3(c,b,c) != c`: `Satisfiable`

Interpretation:

1. for `coupled_100` and `coupled_10000`, neither one-sided endpoint-collapse
   principle is forced, and not even their conjunction is forced,
2. for `coupled_10001`, the single collapse that would already close the
   endpoint equality is still not forced,
3. so the recurring model-separation pattern is stronger than bare endpoint
   failure: it persists even after moving down to the weaker local trigger level
   on the currently tested ultra-hard samples.

This further shifts the current first-order picture away from “a hidden local
collapse is probably inevitable” and toward “the candidate collapses keep
admitting models in which they fail.”
## 16. Red_op bottleneck: the Coq reduction tested in FOF

We encoded the Coq-derived red_op reduction directly as FOF benchmarks to
test whether the μ/fixed-point semantics is doing essential work.

Files:
- [atp/n3_red_op_fixpoint_is_x.p](../atp/n3_red_op_fixpoint_is_x.p)
- [atp/n3_red_op_collapse_forces_triviality.p](../atp/n3_red_op_collapse_forces_triviality.p)
- [atp/n3_red_op_collapse_model_search.p](../atp/n3_red_op_collapse_model_search.p)
- [atp/n3_red_op_full_chain_sanity.p](../atp/n3_red_op_full_chain_sanity.p)

Results:
- chain + fp property → r(x) = x: `CounterSatisfiable`
- chain + algebraic collapse → triviality: `CounterSatisfiable`
- chain + ¬collapse: `Satisfiable`
- chain + fp + head_residual + collapse → triviality: `Theorem`

Interpretation:

1. The μ-semantics is doing essential work at **both junctions** of the
   Coq reduction chain:
   - **Junction 1** (`head_residual_n3`): the chain axioms alone do NOT force
     the fixed point of `red_op(x,−)` to be x. So `head_residual_n3` is a
     genuine consequence of μ-semantics, not derivable algebraically.
   - **Junction 2** (collapse → triviality): even assuming the algebraic form
     of the red_op collapse `∀x. m2(x, m3(x,ω,ω), m3(x,ω,ω)) = ω`, this
     does NOT force triviality without the head_residual linking r(x) to x.
2. Only when both μ-derived facts are present does triviality follow (the
   sanity-check benchmark is a Theorem, confirming the Coq chain).
3. This cleanly demonstrates that the FOF ↔ λ-calculus gap is located
   precisely at the fixed-point semantics, which is where the Coq reduction
   concentrates all the difficulty.