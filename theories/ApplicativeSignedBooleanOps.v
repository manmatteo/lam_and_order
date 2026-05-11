(* Boolean-operation candidate on the signed carrier.

   The carrier is a signed powerset over a recursively tagged token type.
   Control tokens are used to recognize operator codes, while payload tokens
   store a shifted copy of a signed element. This makes it possible to code:
   - sim/top as a constant unary operator,
   - negation as a unary operator,
   - join as a binary operator via a tagged intermediate closure.

   This file only builds the Boolean-operator layer. It does not yet attempt
   to realize S and K on the same application. *)

From Stdlib Require Import Logic.Classical_Prop.

Require Import ApplicativeInfiniteModel ApplicativeGraphDomainModel ApplicativeSignedPowerset.

Section GenericSignedHelpers.

Context {X : Type}.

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

End GenericSignedHelpers.

Inductive signed_code_tag := SimTag | NegTag | JoinTag | JoinArgTag.

Inductive signed_token :=
| tag_tok : signed_code_tag -> signed_token
| lift_tok : signed_token -> signed_token.

Local Notation carrier := (@signed signed_token).

Definition tagged_signed (tag : signed_code_tag) (A : carrier) : carrier.
Proof.
  refine
    {| spos := fun t =>
         match t with
         | tag_tok tag' => tag' = tag
         | lift_tok u => spos A u
         end;
       snegp := fun t =>
         match t with
         | tag_tok tag' => tag' <> tag
         | lift_tok u => snegp A u
         end |}.
  - intros t [Hpos Hneg].
    destruct t as [tag' | u].
    + contradiction.
    + exact ((signed_coherent A u) (conj Hpos Hneg)).
  - intro t.
    destruct t as [tag' | u].
    + destruct (classic (tag' = tag)) as [Heq | Hneq].
      * left. exact Heq.
      * right. exact Hneq.
    + exact (signed_total A u).
Defined.

Definition untag_signed (A : carrier) : carrier.
Proof.
  refine
    {| spos := fun t => spos A (lift_tok t);
       snegp := fun t => snegp A (lift_tok t) |}.
  - intro t.
    exact (signed_coherent A (lift_tok t)).
  - intro t.
    exact (signed_total A (lift_tok t)).
Defined.

Lemma tagged_active : forall tag A, spos (tagged_signed tag A) (tag_tok tag).
Proof.
  intros tag A.
  simpl.
  reflexivity.
Qed.

Lemma tagged_inactive :
  forall tag1 tag2 A,
    tag1 <> tag2 ->
    ~ spos (tagged_signed tag1 A) (tag_tok tag2).
Proof.
  intros tag1 tag2 A Hneq.
  simpl.
  intro Heq.
  apply Hneq.
  symmetry.
  exact Heq.
Qed.

Lemma untag_tagged_signed : forall tag A, untag_signed (tagged_signed tag A) = A.
Proof.
  intros tag A.
  apply signed_ext.
  intro t.
  unfold untag_signed, tagged_signed.
  simpl.
  tauto.
Qed.

Definition sim_code : carrier := tagged_signed SimTag (@signed_zero signed_token).
Definition neg_code : carrier := tagged_signed NegTag (@signed_zero signed_token).
Definition join_code : carrier := tagged_signed JoinTag (@signed_zero signed_token).
Definition join_pending (A : carrier) : carrier := tagged_signed JoinArgTag A.

Definition signed_bool_app (A B : carrier) : carrier :=
  signed_if (spos A (tag_tok SimTag)) (@signed_top signed_token)
    (signed_if (spos A (tag_tok NegTag)) (signed_neg B)
      (signed_if (spos A (tag_tok JoinTag)) (join_pending B)
        (signed_if (spos A (tag_tok JoinArgTag))
           (signed_join (untag_signed A) B)
           (@signed_top signed_token)))).

Theorem signed_bool_app_sim_code : forall A, signed_bool_app sim_code A = signed_top.
Proof.
  intro A.
  unfold signed_bool_app, sim_code.
  rewrite signed_if_true.
  reflexivity.
  apply tagged_active.
Qed.

Theorem signed_bool_app_neg_code : forall A, signed_bool_app neg_code A = signed_neg A.
Proof.
  intro A.
  unfold signed_bool_app, neg_code.
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_true.
  - reflexivity.
  - apply tagged_active.
Qed.

Theorem signed_bool_app_join_stage : forall A, signed_bool_app join_code A = join_pending A.
Proof.
  intro A.
  unfold signed_bool_app, join_code.
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_true.
  - reflexivity.
  - apply tagged_active.
Qed.

Theorem signed_bool_app_join_pending :
  forall A B, signed_bool_app (join_pending A) B = signed_join A B.
Proof.
  intros A B.
  unfold signed_bool_app, join_pending.
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_true.
  - rewrite untag_tagged_signed.
    reflexivity.
  - apply tagged_active.
Qed.

Theorem signed_bool_app_join_code :
  forall A B, signed_bool_app (signed_bool_app join_code A) B = signed_join A B.
Proof.
  intros A B.
  rewrite signed_bool_app_join_stage.
  apply signed_bool_app_join_pending.
Qed.

Lemma signed_join_top_left : forall A : carrier, signed_join signed_top A = signed_top.
Proof.
  intro A.
  apply signed_ext.
  intro t.
  unfold signed_join, signed_top.
  simpl.
  tauto.
Qed.

Lemma signed_join_zero_right : forall A : carrier, signed_join A signed_zero = A.
Proof.
  intro A.
  apply signed_ext.
  intro t.
  unfold signed_join, signed_zero.
  simpl.
  tauto.
Qed.

Theorem sim_map_row_representable : exists A : carrier, forall B : carrier, signed_bool_app sim_code B = signed_join A B.
Proof.
  exists signed_top.
  intro B.
  rewrite signed_bool_app_sim_code.
  symmetry.
  apply signed_join_top_left.
Qed.

Theorem neg_map_not_row_representable :
  ~ exists A : carrier, forall B : carrier, signed_bool_app neg_code B = signed_join A B.
Proof.
  intros [A HA].
  pose proof (HA signed_zero) as Hz.
  rewrite signed_bool_app_neg_code in Hz.
  rewrite signed_join_zero_right in Hz.
  assert (A = signed_top) as Htop.
  { rewrite <- Hz. apply signed_ext. intro t. reflexivity. }
  pose proof (HA signed_top) as Ht.
  rewrite signed_bool_app_neg_code in Ht.
  rewrite Htop in Ht.
  rewrite signed_join_top_left in Ht.
  pose proof (signed_top_neq_zero (inhabits (tag_tok SimTag))) as Hneq.
  apply Hneq.
  symmetry.
  exact Ht.
Qed.

Lemma sim_code_not_in_left_join_image : forall A, signed_bool_app join_code A <> sim_code.
Proof.
  intros A H.
  rewrite signed_bool_app_join_stage in H.
  assert (~ spos (join_pending A) (tag_tok SimTag)) as Hleft.
  { apply tagged_inactive. discriminate. }
  assert (spos sim_code (tag_tok SimTag)) as Hright.
  { apply tagged_active. }
  rewrite <- H in Hright.
  exact (Hleft Hright).
Qed.

Lemma neg_code_not_in_left_join_image : forall A, signed_bool_app join_code A <> neg_code.
Proof.
  intros A H.
  rewrite signed_bool_app_join_stage in H.
  assert (~ spos (join_pending A) (tag_tok NegTag)) as Hleft.
  { apply tagged_inactive. discriminate. }
  assert (spos neg_code (tag_tok NegTag)) as Hright.
  { apply tagged_active. }
  rewrite <- H in Hright.
  exact (Hleft Hright).
Qed.

Theorem signed_bool_app_representable_boolean_ops :
  @representable_boolean_ops carrier signed_bool_app signed_join signed_neg signed_top
    join_code neg_code sim_code.
Proof.
  constructor.
  - exact signed_bool_app_join_code.
  - exact signed_bool_app_sim_code.
  - exact signed_bool_app_neg_code.
Qed.

Theorem signed_bool_app_graph_domain_presentation :
  @graph_domain_presentation carrier signed_bool_app signed_join signed_neg
    signed_zero signed_top join_code neg_code sim_code.
Proof.
  constructor.
  - exact signed_boolean_domain_laws.
  - exact signed_bool_app_representable_boolean_ops.
Qed.

Theorem signed_bool_app_gives_polin :
  applicative_polin_axioms carrier signed_bool_app join_code neg_code sim_code signed_zero.
Proof.
  exact (@graph_domain_presentation_gives_polin
           carrier signed_bool_app signed_join signed_neg signed_zero signed_top
           join_code neg_code sim_code
           signed_bool_app_graph_domain_presentation).
Qed.
