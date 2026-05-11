(* Hybrid Boolean-and-graph candidate on the signed carrier.

   The Boolean operations are handled by explicit control tags, exactly as in
   ApplicativeSignedBooleanOps. Outside those tags, application falls back to
   a standard graph-style positive relation.

   This file records the first combinatory extension of that architecture:
   K is representable via the graph fallback. The same substrate is the local
   test bed for a subsequent S attempt. *)

From Stdlib Require Import Lists.List Logic.Classical_Prop Logic.FunctionalExtensionality Logic.PropExtensionality.
Import ListNotations.

Require Import ApplicativeInfiniteModel ApplicativeGraphDomainModel ApplicativePolinCombinators ApplicativeSignedPowerset.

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

Inductive sk_code_tag := SimTag | NegTag | JoinTag | JoinArgTag.

Inductive sk_token :=
| tag_tok : sk_code_tag -> sk_token
| lift_tok : sk_token -> sk_token
| edge_tok : list sk_token -> sk_token -> sk_token.

Local Notation carrier := (@signed sk_token).

Definition carrier_from_pos (P : sk_token -> Prop) : carrier.
Proof.
  refine {| spos := P; snegp := fun t => ~ P t |}.
  - intros t [HP HnP]. exact (HnP HP).
  - intro t.
    destruct (classic (P t)) as [HP | HnP].
    + left. exact HP.
    + right. exact HnP.
Defined.

Lemma carrier_from_pos_ext :
  forall P Q,
    (forall t, P t <-> Q t) ->
    carrier_from_pos P = carrier_from_pos Q.
Proof.
  intros P Q H.
  apply signed_ext.
  intro t.
  exact (H t).
Qed.

Definition tagged_signed (tag : sk_code_tag) (A : carrier) : carrier.
Proof.
  refine
    {| spos := fun t =>
         match t with
         | tag_tok tag' => tag' = tag
         | lift_tok u => spos A u
         | edge_tok _ _ => False
         end;
       snegp := fun t =>
         match t with
         | tag_tok tag' => tag' <> tag
         | lift_tok u => snegp A u
         | edge_tok _ _ => True
         end |}.
  - intros t [Hpos Hneg].
    destruct t as [tag' | u | a x].
    + contradiction.
    + exact ((signed_coherent A u) (conj Hpos Hneg)).
    + exact Hpos.
  - intro t.
    destruct t as [tag' | u | a x].
    + destruct (classic (tag' = tag)) as [Heq | Hneq].
      * left. exact Heq.
      * right. exact Hneq.
    + exact (signed_total A u).
    + right. exact I.
Defined.

Definition untag_signed (A : carrier) : carrier.
Proof.
  refine
    {| spos := fun t => spos A (lift_tok t);
       snegp := fun t => snegp A (lift_tok t) |}.
  - intro t. exact (signed_coherent A (lift_tok t)).
  - intro t. exact (signed_total A (lift_tok t)).
Defined.

Lemma tagged_active : forall tag A, spos (tagged_signed tag A) (tag_tok tag).
Proof.
  intros tag A. simpl. reflexivity.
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

Definition sim_code : carrier := tagged_signed SimTag (@signed_zero sk_token).
Definition neg_code : carrier := tagged_signed NegTag (@signed_zero sk_token).
Definition join_code : carrier := tagged_signed JoinTag (@signed_zero sk_token).
Definition join_pending (A : carrier) : carrier := tagged_signed JoinArgTag A.

Definition graph_pos_app (A B : carrier) : sk_token -> Prop :=
  fun x => exists a, spos A (edge_tok a x) /\ Forall (fun y => spos B y) a.

Definition graph_app (A B : carrier) : carrier := carrier_from_pos (graph_pos_app A B).

Definition hybrid_app (A B : carrier) : carrier :=
  signed_if (spos A (tag_tok SimTag)) (@signed_top sk_token)
    (signed_if (spos A (tag_tok NegTag)) (signed_neg B)
      (signed_if (spos A (tag_tok JoinTag)) (join_pending B)
        (signed_if (spos A (tag_tok JoinArgTag))
           (signed_join (untag_signed A) B)
           (graph_app A B)))).

Theorem hybrid_app_sim_code : forall A, hybrid_app sim_code A = signed_top.
Proof.
  intro A.
  unfold hybrid_app, sim_code.
  rewrite signed_if_true.
  reflexivity.
  apply tagged_active.
Qed.

Theorem hybrid_app_neg_code : forall A, hybrid_app neg_code A = signed_neg A.
Proof.
  intro A.
  unfold hybrid_app, neg_code.
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_true.
  - reflexivity.
  - apply tagged_active.
Qed.

Theorem hybrid_app_join_stage : forall A, hybrid_app join_code A = join_pending A.
Proof.
  intro A.
  unfold hybrid_app, join_code.
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_true.
  - reflexivity.
  - apply tagged_active.
Qed.

Theorem hybrid_app_join_pending :
  forall A B, hybrid_app (join_pending A) B = signed_join A B.
Proof.
  intros A B.
  unfold hybrid_app, join_pending.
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

Theorem hybrid_app_join_code :
  forall A B, hybrid_app (hybrid_app join_code A) B = signed_join A B.
Proof.
  intros A B.
  rewrite hybrid_app_join_stage.
  apply hybrid_app_join_pending.
Qed.

Definition graph_k_pos : sk_token -> Prop :=
  fun t => exists x, t = edge_tok [x] (edge_tok [] x).

Definition k_code : carrier := carrier_from_pos graph_k_pos.

Lemma Forall_app_join :
  forall (P : sk_token -> Prop) l1 l2,
    Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
Proof.
  intros P l1 l2 Hl1 Hl2.
  induction Hl1.
  - exact Hl2.
  - simpl.
    constructor.
    + exact H.
    + exact IHHl1.
Qed.

Lemma Forall_app_split :
  forall (P : sk_token -> Prop) l1 l2,
    Forall P (l1 ++ l2) -> Forall P l1 /\ Forall P l2.
Proof.
  intros P l1.
  induction l1 as [|x xs IH]; intros l2 H.
  - simpl in H.
    split.
    + constructor.
    + exact H.
  - simpl in H.
    inversion H as [|x' xs' Hx Htail]; subst.
    destruct (IH l2 Htail) as [Hxs Hl2].
    split.
    + constructor.
      * exact Hx.
      * exact Hxs.
    + exact Hl2.
Qed.

Inductive s_trace : list sk_token -> list sk_token -> list sk_token -> Prop :=
| s_trace_nil : s_trace [] [] []
| s_trace_cons : forall y ys b d q,
    s_trace ys d q ->
    s_trace (y :: ys) (edge_tok b y :: d) (b ++ q).

Lemma s_trace_sound :
  forall c d q B C,
    s_trace c d q ->
    Forall B d ->
    Forall C q ->
    Forall (graph_pos_app (carrier_from_pos B) (carrier_from_pos C)) c.
Proof.
  intros c d q B C Htrace.
  induction Htrace; intros HB HQ.
  - constructor.
  - inversion HB as [|d0 ds HBhead HBtail]; subst.
    apply Forall_app_split in HQ as [HCb HCq].
    constructor.
    + exists b.
      split.
      * exact HBhead.
      * exact HCb.
    + apply IHHtrace; assumption.
Qed.

Lemma s_trace_complete :
  forall c B C,
    Forall (graph_pos_app (carrier_from_pos B) (carrier_from_pos C)) c ->
    exists d q,
      s_trace c d q /\
      Forall B d /\
      Forall C q.
Proof.
  intros c B C Hc.
  induction Hc as [|y ys Hy Hys [d [q [Htrace [HBd HCq]]]]].
  - exists [], [].
    repeat split; constructor.
  - destruct Hy as [b [HBy HCb]].
    exists (edge_tok b y :: d), (b ++ q).
    split.
    + apply s_trace_cons.
      exact Htrace.
    + split.
      * constructor.
        -- exact HBy.
        -- exact HBd.
      * apply Forall_app_join; assumption.
Qed.

Definition graph_s_pos : sk_token -> Prop :=
  fun t =>
    exists a c d q w,
      s_trace c d q /\
      t = edge_tok [edge_tok a (edge_tok c w)] (edge_tok d (edge_tok (a ++ q) w)).

Definition s_code : carrier := carrier_from_pos graph_s_pos.

Definition ctrl_free (A : carrier) : Prop := forall tag, ~ spos A (tag_tok tag).

Definition no_ctrl_targets (A : carrier) : Prop :=
  forall a tag, ~ spos A (edge_tok a (tag_tok tag)).

Definition graph_fragment (A : carrier) : Prop := ctrl_free A /\ no_ctrl_targets A.

Lemma ctrl_free_graph_k : ctrl_free k_code.
Proof.
  intros tag Htag.
  unfold k_code, carrier_from_pos, graph_k_pos in Htag.
  destruct Htag as [x Hx].
  discriminate.
Qed.

Lemma no_ctrl_targets_graph_k : no_ctrl_targets k_code.
Proof.
  intros a tag Htag.
  unfold k_code, carrier_from_pos, graph_k_pos in Htag.
  destruct Htag as [x Hx].
  discriminate.
Qed.

Lemma no_ctrl_targets_graph_app_implies_ctrl_free :
  forall A B,
    no_ctrl_targets A ->
    ctrl_free (graph_app A B).
Proof.
  intros A B Hsafe tag Htag.
  unfold graph_app, carrier_from_pos, graph_pos_app in Htag.
  destruct Htag as [a [Ha _]].
  exact (Hsafe a tag Ha).
Qed.

Lemma ctrl_free_graph_s : ctrl_free s_code.
Proof.
  intros tag Htag.
  unfold s_code, carrier_from_pos, graph_s_pos in Htag.
  destruct Htag as [a [c [d [q [w [_ Ht]]]]]].
  discriminate.
Qed.

Lemma no_ctrl_targets_graph_s : no_ctrl_targets s_code.
Proof.
  intros a tag Htag.
  unfold s_code, carrier_from_pos, graph_s_pos in Htag.
  destruct Htag as [a0 [c [d [q [w [_ Ht]]]]]].
  discriminate.
Qed.

Lemma ctrl_free_graph_app_k : forall A, ctrl_free (graph_app k_code A).
Proof.
  intro A.
  apply no_ctrl_targets_graph_app_implies_ctrl_free.
  exact no_ctrl_targets_graph_k.
Qed.

Lemma ctrl_free_graph_app_s1 : forall A, ctrl_free (graph_app s_code A).
Proof.
  intro A.
  apply no_ctrl_targets_graph_app_implies_ctrl_free.
  exact no_ctrl_targets_graph_s.
Qed.

Lemma ctrl_free_graph_app_s2 : forall A B, ctrl_free (graph_app (graph_app s_code A) B).
Proof.
  intros A B tag Htag.
  unfold ctrl_free, graph_app, carrier_from_pos, graph_pos_app, s_code, graph_s_pos in Htag.
  firstorder congruence.
Qed.

Lemma hybrid_app_graph_fallback :
  forall A B,
    ctrl_free A ->
    hybrid_app A B = graph_app A B.
Proof.
  intros A B Hfree.
  unfold hybrid_app.
  rewrite signed_if_false.
  2: { apply Hfree. }
  rewrite signed_if_false.
  2: { apply Hfree. }
  rewrite signed_if_false.
  2: { apply Hfree. }
  rewrite signed_if_false.
  2: { apply Hfree. }
  reflexivity.
Qed.

Lemma graph_pos_app_k_shape :
  forall A y,
    graph_pos_app k_code A y <-> exists x, spos A x /\ y = edge_tok [] x.
Proof.
  intros A y.
  split.
  - intros [a [Ha Hall]].
    unfold k_code, carrier_from_pos, graph_k_pos in Ha.
    destruct Ha as [x Hx].
    inversion Hx; subst.
    pose proof (Forall_inv Hall) as HAx.
    exists x.
    split.
    + exact HAx.
    + reflexivity.
  - intros [x [Hx Hy]].
    subst y.
    exists [x].
    split.
    + unfold k_code, carrier_from_pos, graph_k_pos.
      exists x.
      reflexivity.
    + constructor.
      * exact Hx.
      * constructor.
Qed.

Theorem graph_app_k_law : k_comb_law_at graph_app k_code.
Proof.
  intros A B.
  apply signed_ext.
  intro z.
  unfold graph_app, carrier_from_pos.
  simpl.
  split.
  - intros [a [Ha Hall]].
    apply graph_pos_app_k_shape in Ha.
    destruct Ha as [x [Hx Hxedge]].
    inversion Hxedge; subst.
    exact Hx.
  - intro Hz.
    exists [].
    split.
    + apply graph_pos_app_k_shape.
      exists z.
      split.
      * exact Hz.
      * reflexivity.
    + constructor.
Qed.

Theorem graph_app_s_law : s_comb_law_at graph_app s_code.
Proof.
  intros A B C.
  apply signed_ext.
  intro z.
  unfold graph_app, carrier_from_pos.
  simpl.
  split.
  - intros [qtot [Hlhs HCtot]].
    destruct Hlhs as [d [Hmid HBd]].
    destruct Hmid as [a0 [Hs HA0]].
    unfold s_code, carrier_from_pos, graph_s_pos in Hs.
    destruct Hs as [a [c [d0 [q [w [Htrace Heq]]]]]].
    inversion Heq; subst.
    pose proof (Forall_inv HA0) as HAu.
    apply Forall_app_split in HCtot as [HCa HCq].
    exists c.
    split.
    + exists a.
      split.
      * exact HAu.
      * exact HCa.
    + eapply s_trace_sound; eauto.
  - intros [c [HAc Hbc]].
    destruct HAc as [a [HAu HCa]].
    pose proof (s_trace_complete c (fun t => spos B t) (fun t => spos C t) Hbc)
      as [d [q [Htrace [HBd HCq]]]].
    exists (a ++ q).
    split.
    + exists d.
      split.
      * exists [edge_tok a (edge_tok c z)].
        split.
        -- unfold s_code, carrier_from_pos, graph_pos_app, graph_s_pos.
           exists a.
           exists c.
           exists d.
           exists q.
           exists z.
           split.
           ++ exact Htrace.
           ++ reflexivity.
        -- constructor.
           ++ exact HAu.
           ++ constructor.
      * exact HBd.
    + apply Forall_app_join; assumption.
Qed.

Theorem hybrid_app_k_law : k_comb_law_at hybrid_app k_code.
Proof.
  intros A B.
  rewrite (hybrid_app_graph_fallback k_code A ctrl_free_graph_k).
  rewrite (hybrid_app_graph_fallback (graph_app k_code A) B (ctrl_free_graph_app_k A)).
  apply graph_app_k_law.
Qed.

Theorem hybrid_app_s_law_on_graph_fragment :
  forall A B C,
    graph_fragment A ->
    graph_fragment B ->
    hybrid_app (hybrid_app (hybrid_app s_code A) B) C =
    hybrid_app (hybrid_app A C) (hybrid_app B C).
Proof.
  intros A B C [HA HAsafe] [HB HBsafe].
  rewrite (hybrid_app_graph_fallback s_code A ctrl_free_graph_s).
  rewrite (hybrid_app_graph_fallback (graph_app s_code A) B (ctrl_free_graph_app_s1 A)).
  rewrite (hybrid_app_graph_fallback (graph_app (graph_app s_code A) B) C (ctrl_free_graph_app_s2 A B)).
  rewrite (hybrid_app_graph_fallback A C HA).
  rewrite (hybrid_app_graph_fallback B C HB).
  rewrite (hybrid_app_graph_fallback (graph_app A C) (graph_app B C)
             (no_ctrl_targets_graph_app_implies_ctrl_free A C HAsafe)).
  apply graph_app_s_law.
Qed.

Theorem hybrid_app_representable_boolean_ops :
  @representable_boolean_ops carrier hybrid_app signed_join signed_neg signed_top
    join_code neg_code sim_code.
Proof.
  constructor.
  - exact hybrid_app_join_code.
  - exact hybrid_app_sim_code.
  - exact hybrid_app_neg_code.
Qed.

Theorem hybrid_app_graph_domain_presentation :
  @graph_domain_presentation carrier hybrid_app signed_join signed_neg
    signed_zero signed_top join_code neg_code sim_code.
Proof.
  constructor.
  - exact signed_boolean_domain_laws.
  - exact hybrid_app_representable_boolean_ops.
Qed.

Theorem hybrid_app_gives_polin :
  applicative_polin_axioms carrier hybrid_app join_code neg_code sim_code signed_zero.
Proof.
  exact (@graph_domain_presentation_gives_polin
           carrier hybrid_app signed_join signed_neg signed_zero signed_top
           join_code neg_code sim_code
           hybrid_app_graph_domain_presentation).
Qed.
