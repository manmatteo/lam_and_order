# ATP Benchmarks

This directory contains ATP benchmarks for the `n=3` search.

## Canonical files

These are the benchmarks worth running first.

- `n3_core_axioms.p`
  - bare first-order order-3 equation-set axioms
- `n3_nested_witness_ab.p`
  - first-order first-bridge benchmark
- `n3_nested_witness_ac_given_ab.p`
  - first-order second-bridge benchmark after `a = b`
- `n3_second_bridge_reduced.p`
  - reduced first-order obstruction `b = f(b,b), c = f(c,c)`
- `n3_thf_mu_first_bridge.p`
  - higher-order first bridge with full `mu`
- `n3_thf_mu_second_bridge.p`
  - higher-order second bridge with full `mu`

## Exploratory first-order files

These refine the obstruction but are not primary entry points.

- `n3_nested_helper_1.p`
- `n3_nested_helper_2.p`
- `n3_nested_helper_2_simplified.p`
- `n3_nested_witness_ab_normalized.p`
- `n3_second_bridge_with_diag_idempotence.p`
- `n3_second_bridge_with_diag_invariance.p`
- `n3_second_bridge_with_diag_injectivity.p`
- `n3_second_bridge_with_diag_left_selector.p`
- `n3_second_bridge_with_diag_right_selector.p`
- `n3_second_bridge_with_diag_biselect.p`
- `n3_second_bridge_with_diag_uniqueness.p`
- `n3_alt_c_residual_right_given_ab.p`
- `n3_alt_c_residual_left_given_ab.p`
- `n3_alt_c_nested_h_m3_given_ab.p`
- `n3_alt_c_t3_diag_given_ab.p`
- `n3_alt_c_t3_residual_given_ab.p`
- `n3_alt_c_s3_diag_given_ab.p`
- `n3_alt_c_mix_bs_given_ab.p`

## THF sublemma files

These isolate the `b -> c` bottleneck instead of asking for the full second
bridge in one shot.

- `n3_thf_mu_b_fixed_given_ab.p`
- `n3_thf_mu_c_fixed_given_ab.p`
- `n3_thf_mu_second_bridge_with_diag_uniqueness.p`

## Current status

- The paper already contains the core structural diagnosis: after the first
  bridge, the problem collapses to diagonal fixed points and the `b -> c`
  passage becomes the bottleneck.
- The genuinely new ATP contribution here is not that diagnosis itself, but the
  benchmark-level refinement:
  - first-order reduction to explicit fixed-point obstruction files,
  - systematic failed `C`-families,
  - surrogate-axiom ladder,
  - Leo-III proof of the full-`mu` first bridge.