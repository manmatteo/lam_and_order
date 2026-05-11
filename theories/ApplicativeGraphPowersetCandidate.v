(* Limits of the standard graph-powerset route.

  Fix an injective edge constructor edge : list X -> X -> X and the usual
  graph-style application on predicates X -> Prop.

  The relevant surviving fact is negative: application is monotone in its
  right argument for the Boolean order induced by union. Therefore the
  abstract collapse theorem from ApplicativeGraphDomainModel applies, and the
  standard graph-powerset application cannot realize the standard Boolean
  operations, with or without S and K, on any inhabited carrier. *)

From Stdlib Require Import Lists.List Logic.Classical_Prop Logic.FunctionalExtensionality Logic.PropExtensionality.

Require Import ApplicativeGraphDomainModel.

Section GenericPowerset.

Context {X : Type}.

Definition gset := X -> Prop.

Definition gzero : gset := fun _ => False.
Definition gtop : gset := fun _ => True.
Definition gjoin (A B : gset) : gset := fun x => A x \/ B x.
Definition gneg (A : gset) : gset := fun x => ~ A x.

Lemma gset_ext : forall A B : gset, (forall x, A x <-> B x) -> A = B.
Proof.
  intros A B H.
  apply functional_extensionality.
  intro x.
  apply propositional_extensionality.
  apply H.
Qed.

Theorem gset_boolean_domain_laws :
  @boolean_domain_laws gset gjoin gneg gzero gtop.
Proof.
  constructor; intros.
  - apply gset_ext. intro t. unfold gjoin. tauto.
  - apply gset_ext. intro t. unfold gjoin. tauto.
  - apply gset_ext. intro t. unfold gjoin. tauto.
  - apply gset_ext. intro t. unfold gjoin, gzero. tauto.
  - apply gset_ext. intro t. unfold gjoin, gtop. tauto.
  - apply gset_ext. intro t. unfold gjoin, gneg, gtop.
    split.
    + intro H. exact I.
    + intro H. apply classic.
  - apply gset_ext. intro t. unfold gneg. tauto.
  - apply gset_ext. intro t. unfold gneg, gtop, gzero. tauto.
  - apply gset_ext. intro t. unfold gjoin, gneg, meet_op. tauto.
  - apply gset_ext. intro t. unfold gjoin, gneg, meet_op. tauto.
Qed.

Lemma gset_domain_le_spec :
  forall A B,
    @domain_le gset gjoin A B <-> forall x, A x -> B x.
Proof.
  intros A B.
  unfold domain_le, gjoin.
  split.
  - intros H x HAx.
    pose proof (f_equal (fun S : gset => S x) H) as Hx.
    change ((A x \/ B x) = B x) in Hx.
    rewrite <- Hx.
    left.
    exact HAx.
  - intro H.
    apply gset_ext.
    intro x.
    split.
    + intro HAx.
      destruct HAx as [HAx | HBx].
      * exact (H x HAx).
      * exact HBx.
    + intro HBx.
      right.
      exact HBx.
Qed.

Lemma gtop_neq_gzero :
  inhabited X ->
  gtop <> gzero.
Proof.
  intros [x0] Heq.
  pose proof (f_equal (fun S : gset => S x0) Heq) as Hx.
  change (True = False) in Hx.
  assert (False).
  {
    rewrite <- Hx.
    exact I.
  }
  contradiction.
Qed.

Section GraphApplication.

Context (edge : list X -> X -> X).

Hypothesis edge_inj :
  forall a x b y,
    edge a x = edge b y -> a = b /\ x = y.

Definition graph_app (A B : gset) : gset :=
  fun x => exists a, A (edge a x) /\ Forall B a.

Lemma graph_app_monotone_right :
  forall A B C,
    (forall x, B x -> C x) ->
    forall x, graph_app A B x -> graph_app A C x.
Proof.
  intros A B C HBC x [a [Ha Hall]].
  exists a.
  split.
  - exact Ha.
  - clear Ha.
    induction Hall.
    + constructor.
    + constructor.
      * apply HBC. exact H.
      * exact IHHall.
Qed.

Lemma graph_app_coded_unary_monotone :
  forall u,
    @coded_unary_monotone gset graph_app gjoin u.
Proof.
  intros u A B Hab.
  pose proof (proj1 (gset_domain_le_spec A B) Hab) as Hsub.
  apply (proj2 (gset_domain_le_spec (graph_app u A) (graph_app u B))).
  intros x Hx.
  eapply graph_app_monotone_right.
  - exact Hsub.
  - exact Hx.
Qed.

Lemma graph_app_right_monotone :
  @app_right_monotone gset graph_app gjoin.
Proof.
  exact graph_app_coded_unary_monotone.
Qed.

Theorem no_graph_neg_code :
  inhabited X ->
  forall neg0, ~ (forall A, graph_app neg0 A = gneg A).
Proof.
  intros Hinh neg0 Hneg.
  assert (Hgneg_mono : @unary_monotone gset gjoin gneg).
  {
    intros A B Hab.
    pose proof (graph_app_coded_unary_monotone neg0) as Hmono.
    unfold coded_unary_monotone, unary_monotone in Hmono.
    specialize (Hmono A B Hab).
    rewrite (Hneg A) in Hmono.
    rewrite (Hneg B) in Hmono.
    exact Hmono.
  }
  pose proof (@monotone_neg_forces_collapse
                gset gjoin gneg gzero gtop
                gset_boolean_domain_laws Hgneg_mono) as Hcollapse.
  exact (gtop_neq_gzero Hinh Hcollapse).
Qed.

Corollary no_graph_boolean_codes :
  inhabited X ->
  forall join0 neg0 sim0,
    ~ @representable_boolean_ops gset graph_app gjoin gneg gtop join0 neg0 sim0.
Proof.
  intros Hinh join0 neg0 sim0 Hrepr.
  destruct Hrepr as [_ _ Hneg].
  eapply no_graph_neg_code.
  - exact Hinh.
  - intro A.
    apply Hneg.
Qed.

Corollary no_graph_domain_presentation :
  inhabited X ->
  forall join0 neg0 sim0,
    ~ @graph_domain_presentation
        gset graph_app gjoin gneg gzero gtop join0 neg0 sim0.
Proof.
  intros Hinh join0 neg0 sim0 Hpres.
  pose proof (@right_monotone_graph_domain_presentation_forces_collapse
                gset graph_app gjoin gneg gzero gtop join0 neg0 sim0
                Hpres graph_app_right_monotone) as Hcollapse.
  exact (gtop_neq_gzero Hinh Hcollapse).
Qed.

Corollary no_graph_domain_sk_presentation :
  inhabited X ->
  forall join0 neg0 sim0 s0 k0,
    ~ @graph_domain_sk_presentation
        gset graph_app gjoin gneg gzero gtop join0 neg0 sim0 s0 k0.
Proof.
  intros Hinh join0 neg0 sim0 s0 k0 Hpres.
  pose proof (@right_monotone_graph_domain_sk_presentation_forces_collapse
                gset graph_app gjoin gneg gzero gtop join0 neg0 sim0 s0 k0
                Hpres graph_app_right_monotone) as Hcollapse.
  exact (gtop_neq_gzero Hinh Hcollapse).
Qed.

End GraphApplication.

End GenericPowerset.