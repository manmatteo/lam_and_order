(* First concrete graph/domain candidate: subsets of nat.

   Positive result:
   - with classical logic, predicates nat -> Prop form a Boolean algebra,
     so they satisfy the Boolean side of the graph/domain interface.

   Negative result:
   - the stronger reflexive-domain recipe from ApplicativeReflexiveDomain,
     which asks for a code for every unary endomap on the carrier, cannot be
     instantiated on this powerset carrier. A diagonal argument blocks it.

   So this file isolates the current situation precisely:
   powersets solve the Boolean side, but not the full reflexive/reifier side. *)

From Stdlib Require Import Logic.Classical_Prop Logic.FunctionalExtensionality Logic.PropExtensionality.

Require Import ApplicativeGraphDomainModel ApplicativeReflexiveDomain.

Definition pset := nat -> Prop.

Definition pzero : pset := fun _ => False.
Definition ptop : pset := fun _ => True.
Definition pjoin (A B : pset) : pset := fun n => A n \/ B n.
Definition pneg (A : pset) : pset := fun n => ~ A n.

Lemma pset_ext : forall A B : pset, (forall n, A n <-> B n) -> A = B.
Proof.
  intros A B H.
  apply functional_extensionality.
  intro n.
  apply propositional_extensionality.
  apply H.
Qed.

Theorem pset_boolean_domain_laws :
  @boolean_domain_laws pset pjoin pneg pzero ptop.
Proof.
  constructor; intros.
  - apply pset_ext. intro n. unfold pjoin. tauto.
  - apply pset_ext. intro n. unfold pjoin. tauto.
  - apply pset_ext. intro n. unfold pjoin. tauto.
  - apply pset_ext. intro n. unfold pjoin, pzero. tauto.
  - apply pset_ext. intro n. unfold pjoin, ptop. tauto.
  - apply pset_ext. intro n. unfold pjoin, pneg, ptop.
    split.
    + intro H.
      exact I.
    + intro H.
      apply classic.
  - apply pset_ext. intro n. unfold pneg. tauto.
  - apply pset_ext. intro n. unfold pneg, ptop, pzero. tauto.
  - apply pset_ext. intro n. unfold pjoin, pneg, meet_op. tauto.
  - apply pset_ext. intro n. unfold pjoin, pneg, meet_op. tauto.
Qed.

Theorem no_pset_unary_reifier :
  forall (app0 : pset -> pset -> pset) (reify : (pset -> pset) -> pset),
    ~ (forall f x, app0 (reify f) x = f x).
Proof.
  intros app0 reify Hreify.
  set (diag := fun X : pset => fun n => ~ app0 X X n).
  set (d := reify diag).
  pose proof (Hreify diag d) as Hd.
  pose proof (f_equal (fun s : pset => s 0) Hd) as H0.
  unfold diag in H0.
  simpl in H0.
  change (app0 d d 0 = ~ app0 d d 0) in H0.
  set (P := app0 d d 0) in *.
  assert (P <-> ~ P) as HP.
  { split; intro Hp.
    - rewrite H0 in Hp. exact Hp.
    - rewrite <- H0 in Hp. exact Hp.
  }
  destruct HP as [HP1 HP2].
  assert (~ P) as HnP.
  { intro Hp. exact (HP1 Hp Hp). }
  exact (HnP (HP2 HnP)).
Qed.

Corollary no_pset_reflexive_domain_recipe :
  forall (app0 : pset -> pset -> pset) (reify : (pset -> pset) -> pset),
    ~ (forall f x, app0 (reify f) x = f x).
Proof.
  exact no_pset_unary_reifier.
Qed.