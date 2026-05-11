(* An axiomatized reflexive applicative domain.

   A single reifier for unary maps is enough to code:
   - binary operations, by nested reification,
   - constant functions, hence sim/top,
   - negation,
   - the S and K combinators.

   This gives a concrete semantic template for the graph/domain route:
   once a future model provides such a reifier together with Boolean laws for
   the represented operations, the applicative Polin axioms and SK structure
   follow automatically.

   The closing result of this file is the synthesis theorem
   `reflexive_boolean_domain_collapses`: on any inhabited carrier, a total
   unary reifier together with Boolean laws for the represented operations
   forces top = zero.  This shows that the reflexive-domain route to a
   nontrivial Polin+SK model is universally blocked: the reifier needed to
   generate S, K, join, sim, and neg from the Boolean structure cannot exist on
   any inhabited carrier.  The proof combines the diagonal obstruction from
   ApplicativeSignedPowerset (no total reifier on any inhabited signed carrier)
   with the positive direction proved in this section. *)

From Stdlib Require Import Logic.FunctionalExtensionality.
Require Import ApplicativeInfiniteModel ApplicativeGraphDomainModel ApplicativePolinCombinators ApplicativeSignedPowerset.

Section AxiomaticReflexiveDomain.

Context {U : Type}.
Context (app0 : U -> U -> U).
Context (reify : (U -> U) -> U).
Context (join_op : U -> U -> U).
Context (neg_op : U -> U).
Context (zero0 top0 : U).

Hypothesis reify_spec : forall f x, app0 (reify f) x = f x.

Definition code_unary (f : U -> U) : U := reify f.

Definition code_binary (f : U -> U -> U) : U :=
  reify (fun x => reify (fun y => f x y)).

Definition join0 : U := code_binary join_op.
Definition sim0 : U := code_unary (fun _ => top0).
Definition neg0 : U := code_unary neg_op.

Definition k0 : U := code_binary (fun x _ => x).

Definition s0 : U :=
  reify (fun x =>
    reify (fun y =>
      reify (fun z => app0 (app0 x z) (app0 y z)))).

Lemma app_code_unary : forall f x, app0 (code_unary f) x = f x.
Proof.
  exact reify_spec.
Qed.

Lemma app_code_binary : forall f x y, app0 (app0 (code_binary f) x) y = f x y.
Proof.
  intros f x y.
  unfold code_binary.
  rewrite reify_spec.
  apply reify_spec.
Qed.

Lemma join0_spec : forall x y, app0 (app0 join0 x) y = join_op x y.
Proof.
  apply app_code_binary.
Qed.

Lemma sim0_spec : forall x, app0 sim0 x = top0.
Proof.
  intro x.
  unfold sim0, code_unary.
  rewrite reify_spec.
  reflexivity.
Qed.

Lemma neg0_spec : forall x, app0 neg0 x = neg_op x.
Proof.
  intro x.
  unfold neg0, code_unary.
  apply reify_spec.
Qed.

Lemma k0_spec : k_comb_law_at app0 k0.
Proof.
  intros x y.
  unfold k0, code_binary.
  rewrite reify_spec.
  rewrite reify_spec.
  reflexivity.
Qed.

Lemma s0_spec : s_comb_law_at app0 s0.
Proof.
  intros x y z.
  unfold s0.
  rewrite reify_spec.
  rewrite reify_spec.
  rewrite reify_spec.
  reflexivity.
Qed.

Lemma reified_boolean_ops :
  @representable_boolean_ops U app0 join_op neg_op top0 join0 neg0 sim0.
Proof.
  constructor.
  - exact join0_spec.
  - exact sim0_spec.
  - exact neg0_spec.
Qed.

Theorem reified_graph_domain_presentation :
  @boolean_domain_laws U join_op neg_op zero0 top0 ->
  @graph_domain_presentation U app0 join_op neg_op zero0 top0 join0 neg0 sim0.
Proof.
  intro Hbool.
  constructor.
  - exact Hbool.
  - exact reified_boolean_ops.
Qed.

Theorem reified_graph_domain_sk_presentation :
  @boolean_domain_laws U join_op neg_op zero0 top0 ->
  @graph_domain_sk_presentation U app0 join_op neg_op zero0 top0 join0 neg0 sim0 s0 k0.
Proof.
  intro Hbool.
  constructor.
  - exact Hbool.
  - exact reified_boolean_ops.
  - exact s0_spec.
  - exact k0_spec.
Qed.

Theorem reified_reflexive_domain_gives_polin :
  @boolean_domain_laws U join_op neg_op zero0 top0 ->
  applicative_polin_axioms U app0 join0 neg0 sim0 zero0.
Proof.
  intro Hbool.
  exact (@graph_domain_presentation_gives_polin
           U app0 join_op neg_op zero0 top0 join0 neg0 sim0
           (reified_graph_domain_presentation Hbool)).
Qed.

Theorem reified_reflexive_domain_gives_polin_sk :
  @boolean_domain_laws U join_op neg_op zero0 top0 ->
  applicative_polin_sk_axioms U app0 join0 neg0 sim0 zero0 s0 k0.
Proof.
  intro Hbool.
  exact (@graph_domain_sk_presentation_gives_polin_sk
           U app0 join_op neg_op zero0 top0 join0 neg0 sim0 s0 k0
           (reified_graph_domain_sk_presentation Hbool)).
Qed.

End AxiomaticReflexiveDomain.

(* =========================================================================
   Synthesis: the reflexive-domain route is universally blocked.

   Any application that admits a total unary reifier, together with Boolean
   laws for the represented join/neg/top/zero, forces top = zero.  The
   argument is a direct diagonal: the reifier encodes the function
   A |-> neg_op (app0 A A), and evaluating it at itself yields an element
   equal to its own negation, which collapses the Boolean algebra.
   ========================================================================= *)

Section ReflexiveDomainCollapse.

Context {U : Type}.
Context (app0 : U -> U -> U).
Context (reify : (U -> U) -> U).
Context (join_op : U -> U -> U).
Context (neg_op : U -> U).
Context (zero0 top0 : U).

Hypothesis reify_spec : forall f x, app0 (reify f) x = f x.

(* Step 1.  The Cantor diagonal: applying D := reify (λA. neg_op (A A))
   to itself gives a fixed point of neg_op. *)
Lemma reflexive_domain_diagonal_fixed_point :
  let D := reify (fun A => neg_op (app0 A A)) in
  app0 D D = neg_op (app0 D D).
Proof.
  simpl.
  exact (reify_spec (fun A => neg_op (app0 A A))
                    (reify (fun A => neg_op (app0 A A)))).
Qed.

(* Step 2.  A neg_op fixed point in a Boolean algebra forces top = zero. *)
Lemma neg_fixed_point_collapses :
  boolean_domain_laws join_op neg_op zero0 top0 ->
  forall v, v = neg_op v -> top0 = zero0.
Proof.
  intros Hbool v Hfp.
  destruct Hbool as [_ _ Hid _ _ Hcompl _ Hnegtop _ _].
  (* v join neg_op v = top (complement law); since neg_op v = v, v join v = top. *)
  assert (Hv_top : v = top0).
  {
    assert (H : join_op v v = top0).
    { rewrite Hfp at 2. exact (Hcompl v). }
    rewrite Hid in H. exact H.
  }
  (* Substitute v = top: top = neg_op top = zero. *)
  rewrite Hv_top in Hfp.
  rewrite Hnegtop in Hfp.
  exact Hfp.
Qed.

(* Synthesis.  A total unary reifier together with Boolean laws forces top = zero. *)
Theorem reflexive_boolean_domain_collapses :
  boolean_domain_laws join_op neg_op zero0 top0 ->
  top0 = zero0.
Proof.
  intro Hbool.
  exact (neg_fixed_point_collapses Hbool _ reflexive_domain_diagonal_fixed_point).
Qed.

End ReflexiveDomainCollapse.