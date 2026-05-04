# Leo-III Summary for the n=3 Search

This note records what the higher-order prover Leo-III established on the THF
benchmarks for the `n=3` search.

## 1. First bridge with full `mu` is provable

File:
- `atp/n3_thf_mu_first_bridge.p`

Command:
- `NIXPKGS_ALLOW_UNSUPPORTED_SYSTEM=1 nix-shell -p leo3-bin --run "leo3 atp/n3_thf_mu_first_bridge.p"`

Result:
- `SZS status Theorem`
- about `7.6s` wall time
- about `7.4s` effective reasoning time

This is the strongest positive ATP result so far on the higher-order side: the
first bridge can be proved directly from the full `mu` axiom, without manually
unfolding the witness equations into a first-order surrogate.

### Proof shape

Leo-III reports that the derivation uses:
- `a_witness`
- `b_witness`
- `mu_def`
- `eq_head`
- `eq_step_1`
- `eq_step_2`

It does **not** use:
- `eq_last`

Operationally, the proof does the following.

1. Unfold `a` once via `mu_def`, obtaining an equation of the form
   `f(...) = a`.
2. Unfold `b` twice via `mu_def`, obtaining an equation of the form
   `f(...) = b`.
3. Rewrite both arguments of `f` using `eq_step_2`, `eq_step_1`, and
   `eq_head` until they coincide.
4. Conclude `a = b`.

This confirms that the first bridge is not merely an artifact of the earlier
first-order witness encoding. It survives at the full higher-order `mu` level.

## 2. THF second bridge is substantially harder

File:
- `atp/n3_thf_mu_second_bridge.p`

This benchmark keeps the full `mu` witnesses for `a` and `b`, adds the
first-bridge axiom `a = b`, uses the witness equation

- `c = f(m3(a,b,c), m3(a,b,c))`

and asks whether `a = c` follows.

Commands tried:
- `NIXPKGS_ALLOW_UNSUPPORTED_SYSTEM=1 nix-shell -p leo3-bin --run "leo3 atp/n3_thf_mu_second_bridge.p"`
- `NIXPKGS_ALLOW_UNSUPPORTED_SYSTEM=1 nix-shell -p leo3-bin --run "leo3 atp/n3_thf_mu_second_bridge.p -c"`
- `NIXPKGS_ALLOW_UNSUPPORTED_SYSTEM=1 nix-shell -p leo3-bin --run "leo3 atp/n3_thf_mu_second_bridge.p -t 180 -n 4"`
- `NIXPKGS_ALLOW_UNSUPPORTED_SYSTEM=1 nix-shell -p leo3-bin --run "leo3 atp/n3_thf_mu_second_bridge.p -t 180 -s"`

Results:
- default theorem mode: `SZS status Timeout` at about `95s`
- counter-satisfiable mode: `SZS status Timeout` at about `98s`
- `-t 180 -n 4`: `SZS status Timeout` at about `189s`
- `-t 180 -s`: `SZS status Timeout` at about `180s`

So the higher-order second bridge is currently **inconclusive** in Leo-III.
Unlike the first bridge, the prover does not find a proof quickly, but it also
does not certify counter-satisfiability in the runs tried so far.

## 3. THF sublemma batch for the `b -> c` bottleneck

To avoid spending all search effort on the monolithic second-bridge benchmark,
we split the problem into smaller THF lemmas.

Files:
- `atp/n3_thf_mu_b_fixed_given_ab.p`
- `atp/n3_thf_mu_c_fixed_given_ab.p`
- `atp/n3_thf_mu_second_bridge_with_diag_uniqueness.p`

Results:
- `n3_thf_mu_b_fixed_given_ab.p`: `SZS status Theorem` in about `2.5s`
- `n3_thf_mu_c_fixed_given_ab.p`: `SZS status Theorem` in about `0.3s`
- `n3_thf_mu_second_bridge_with_diag_uniqueness.p`: `SZS status Theorem` in about `14.8s`

Interpretation:

1. Leo-III confirms at the THF level that after adding `a = b`, the `b`
   witness becomes a diagonal fixed point:
   - `b = f(b,b)`
2. Leo-III also confirms that the `c` witness becomes a diagonal fixed point:
   - `c = f(c,c)`
3. If one adds uniqueness of diagonal fixed points as an explicit surrogate
   axiom, the second bridge closes.

So the higher-order benchmark behaves in the same structural way as the
first-order reduction: the real issue is not getting to diagonal fixed points,
but proving that the relevant diagonal fixed point is unique.

## 4. Current interpretation

The combined ATP picture is now:

1. Vampire proves the first bridge in the first-order witness abstraction.
2. Leo-III proves the first bridge again at the full higher-order `mu` level.
3. The second bridge remains the real bottleneck.
4. First-order encodings expose a persistent diagonal fixed-point obstruction.
5. Higher-order Leo-III search does not currently remove that obstruction, but
   it also does not yet show that the THF second bridge is impossible.

This makes Leo-III useful in a very specific way: it validates that the
higher-order `mu` semantics are already strong enough for the first bridge, so
any remaining obstruction is genuinely concentrated in the `b`-to-`c` passage.

## 5. Next useful directions

The most useful follow-up experiments are probably:

1. build smaller THF lemmas that isolate the `b`-to-`c` transition,
2. try a second higher-order prover such as Leo-III plus external ATP support
   or another THF prover,
3. map the successful Leo-III first-bridge proof back to a clean Lean or Rocq
   lemma.

## 6. Weaker shape-restricted surrogates

We then tested weaker surrogates that talk only about fixed points of the
specific `c`-shape operator

- `z |-> f(m3(a,b,z), m3(a,b,z))`

instead of all diagonal fixed points of `f`.

Files:
- `atp/n3_thf_mu_b_cshape_fixed_given_ab.p`
- `atp/n3_thf_mu_second_bridge_with_cshape_uniqueness.p`
- `atp/n3_thf_mu_second_bridge_with_cshape_biselect.p`
- `atp/n3_thf_bc_with_cshape_uniqueness.p`
- `atp/n3_thf_bc_with_cshape_biselect.p`

Results:
- `n3_thf_mu_b_cshape_fixed_given_ab.p`: `SZS status Theorem` in about `1.8s`
- `n3_thf_mu_second_bridge_with_cshape_uniqueness.p`: `SZS status Timeout` at about `60s`
- `n3_thf_mu_second_bridge_with_cshape_biselect.p`: `SZS status Timeout` at about `61s`
- `n3_thf_bc_with_cshape_uniqueness.p`: `SZS status Theorem` in about `0.8s`
- `n3_thf_bc_with_cshape_biselect.p`: `SZS status Theorem` in about `0.4s`

Interpretation:

1. Leo-III proves that `b` itself satisfies the same `c`-shape fixed-point
   equation as `c`.
2. The weaker shape-restricted surrogates are mathematically sufficient to force
   `b = c` once the fixed-point facts are supplied explicitly.
3. However, Leo-III times out when asked to combine those surrogates with the
   full witness-unfolding context in a single benchmark.

So the limitation here is not that the weaker surrogates are too weak. The
limitation is ATP search in the larger benchmark. This strongly supports a
lemma-factoring strategy for the higher-order proof: isolate the fixed-point
facts first, then apply the surrogate principle in a separate lemma.

## 7. Typed hard-frontier screening of nested post-bridge witnesses

We also exported a typed THF version of the new hard post-bridge frontier under
- [atp/generated_coupling_hard_thf](../atp/generated_coupling_hard_thf)

The representative benchmark
- [atp/generated_coupling_hard_thf/coupled_10.p](../atp/generated_coupling_hard_thf/coupled_10.p)

asks Leo-III to prove `b = c` from the typed core axioms together with the
post-bridge equations

- `b = f(m2(b,c,m3(b,c,b)), m2(b,c,m3(b,c,c)))`
- `c = f(m2(b,c,m3(b,c,b)), m2(b,m3(c,b,c),b))`

At the tested budget (`-t 10`), Leo-III returns `Timeout` on this typed hard
benchmark.

This is weaker information than a countermodel, but it is still useful:

1. Leo-III no longer rejects the input format once the hard frontier is
   exported directly in THF.
2. The typed higher-order prover also does not quickly collapse these harder
   nested witnesses to a proof of `b = c`.
3. So the current hard post-bridge candidates appear genuinely nontrivial for
   both ATP regimes: first-order Vampire finds countermodels quickly, while
   higher-order Leo-III at least does not dispatch the typed analogue easily.

The practical takeaway is that the new hard frontier is a better stress test
than the earlier tiny pair systems, even though it has not yet produced a proof
or a decisive higher-order refutation.

## 8. Stronger Leo-III runs and third-tier factorizations

We then pushed the typed hard frontier a bit further.

First, running Leo-III on
- [atp/generated_coupling_hard_thf/coupled_10.p](../atp/generated_coupling_hard_thf/coupled_10.p)

with a stronger local configuration (`-t 30 -n 4 -s`) no longer produced a raw
timeout. Instead Leo-III returned `SZS status GaveUp` very quickly. So this
benchmark is not merely surviving because the default budget is too small.

Second, attempting external ATP support via Leo-III's `-a` option was not
useful in the current macOS/Nix environment: the temporary external-run wrapper
failed with repeated `TreeLimitedRun: cannot execute binary file` warnings.
So ATP-assisted Leo-III runs are currently an environment issue rather than a
mathematical result.

Third, we built a third-tier typed frontier under
- [atp/generated_coupling_ultra_hard_thf](../atp/generated_coupling_ultra_hard_thf)

that requires both `M[2]` and `M[3]` to appear on every side of the post-bridge
equations, and a factored THF batch under
- [atp/generated_coupling_ultra_hard_factored_thf](../atp/generated_coupling_ultra_hard_factored_thf)

Results on the screened sample:

1. monolithic ultra-hard THF benchmarks still `Timeout` at `10s`,
2. the factored bridge-from-components file is immediately `Theorem`, as expected,
3. the factored left-component lemma for `coupled_10` is also `Theorem`,
4. but the factored right-component lemma for `coupled_10` still `Timeout`s at `10s`.

This is the most useful new higher-order localization result from the batch:
for at least this representative ultra-hard witness, the genuine bottleneck is
already visible in the right-component equality subgoal.

Pushing the same factored right-component file with a stronger local Leo-III
configuration (`-t 30 -n 4 -s`) does not change that qualitative picture.
Instead of a raw timeout, Leo-III returns `SZS status GaveUp` quickly on
- [atp/generated_coupling_ultra_hard_factored_thf/coupled_10_right.p](../atp/generated_coupling_ultra_hard_factored_thf/coupled_10_right.p)

So this subgoal appears to be a genuine search bottleneck, not merely a case of
insufficient default budget.

We also tested the two obvious inner-collapse sublemmas directly in THF:

- [atp/n3_thf_coupled10_inner_b_fixed.p](../atp/n3_thf_coupled10_inner_b_fixed.p)
- [atp/n3_thf_coupled10_inner_c_fixed.p](../atp/n3_thf_coupled10_inner_c_fixed.p)

Under the same stronger Leo-III configuration (`-t 30 -n 4 -s`), both return
`SZS status GaveUp` quickly.

So the typed higher-order picture matches the first-order one in a useful way:

1. neither inner-collapse principle is seen as an easy consequence,
2. the right-component equality is not seen as an easy consequence either,
3. the real issue is therefore already present at the level of these small
   localized subgoals, not just in the monolithic bridge benchmark.