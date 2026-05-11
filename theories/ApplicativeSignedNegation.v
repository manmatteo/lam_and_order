(* Negation foothold on the signed carrier.

  This file records the first concrete application on the active signed
  carrier: a distinguished code that realizes Boolean negation exactly.

  The point is not to present a final model, but to fix one essential fact:
  represented negation is achievable once application is allowed to inspect
  both polarities. As expected, that application lies outside the monotone
  routes already ruled out in ApplicativeGraphDomainModel. *)

From Stdlib Require Import Logic.Classical_Prop.

Require Import ApplicativeGraphDomainModel ApplicativeSignedPowerset.

Section SignedNegationApplication.

Context {X : Type}.
Context (neg_point : X).

Local Notation signedX := (@signed X).

Definition signed_if (P : Prop) (A B : signedX) : signedX.
Proof.
  refine
    {| spos := fun x => (P /\ spos A x) \/ (~ P /\ spos B x);
       snegp := fun x => (P /\ snegp A x) \/ (~ P /\ snegp B x) |}.
  - intros x [Hpos Hneg].
    destruct Hpos as [[HP HPA] | [HnP HPB]];
      destruct Hneg as [[HP' HNA] | [HnP' HNB]].
    + exact ((signed_coherent A x) (conj HPA HNA)).
    + exact (HnP' HP).
    + exact (HnP HP').
    + exact ((signed_coherent B x) (conj HPB HNB)).
  - intro x.
    destruct (classic P) as [HP | HnP].
    + destruct (signed_total A x) as [HPA | HNA].
      * left. left. split; assumption.
      * right. left. split; assumption.
    + destruct (signed_total B x) as [HPB | HNB].
      * left. right. split; assumption.
      * right. right. split; assumption.
Defined.

Lemma signed_if_true : forall P (A B : signedX), P -> signed_if P A B = A.
Proof.
  intros P A B HP.
  apply signed_ext.
  intro x.
  unfold signed_if.
  simpl.
  tauto.
Qed.

Lemma signed_if_false : forall P (A B : signedX), ~ P -> signed_if P A B = B.
Proof.
  intros P A B HnP.
  apply signed_ext.
  intro x.
  unfold signed_if.
  simpl.
  tauto.
Qed.

Definition signed_singleton (x0 : X) : signedX.
Proof.
  refine {| spos := fun x => x = x0; snegp := fun x => x <> x0 |}.
  - intros x [Hx Hnx]. contradiction.
  - intro x.
    destruct (classic (x = x0)) as [Hx | Hnx].
    + left. exact Hx.
    + right. exact Hnx.
Defined.

Definition signed_neg_code : signedX := signed_singleton neg_point.

Lemma signed_neg_code_active : spos signed_neg_code neg_point.
Proof.
  unfold signed_neg_code, signed_singleton.
  simpl.
  reflexivity.
Qed.

Definition signed_neg_app (A B : signedX) : signedX :=
  signed_if (spos A neg_point) (signed_neg B) signed_top.

Theorem signed_neg_app_code : forall A, signed_neg_app signed_neg_code A = signed_neg A.
Proof.
  intro A.
  unfold signed_neg_app.
  apply signed_if_true.
  exact signed_neg_code_active.
Qed.

Lemma signed_neg_code_not_monotone :
  inhabited X ->
  ~ @coded_unary_monotone signedX signed_neg_app signed_join signed_neg_code.
Proof.
  intros Hinh Hmono.
  assert (Hnegmono : @unary_monotone signedX signed_join signed_neg).
  {
    intros A B Hab.
    unfold coded_unary_monotone, unary_monotone in Hmono.
    specialize (Hmono A B Hab).
    rewrite (signed_neg_app_code A) in Hmono.
    rewrite (signed_neg_app_code B) in Hmono.
    exact Hmono.
  }
  exact (signed_neg_not_monotone Hinh Hnegmono).
Qed.

Theorem signed_neg_app_not_right_monotone :
  inhabited X ->
  ~ @app_right_monotone signedX signed_neg_app signed_join.
Proof.
  intros Hinh Happ.
  apply (signed_neg_code_not_monotone Hinh).
  exact (Happ signed_neg_code).
Qed.

End SignedNegationApplication.