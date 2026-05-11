(* Control-safe hybrid Boolean-and-graph application on the signed carrier.

   This variant reserves the control namespace by construction: the graph
   fallback never produces bare control tags. Boolean operators remain explicit
   control codes, K is handled by an explicit two-stage control code, and the
   graph-coded S law improves from the previous graph-fragment hypothesis to
   plain control-freeness of its first two arguments. *)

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

Inductive sk_code_tag :=
| SimTag
| NegTag
| JoinTag
| JoinArgTag
| KTag
| KArgTag.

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
Definition k_code : carrier := tagged_signed KTag (@signed_zero sk_token).
Definition k_pending (A : carrier) : carrier := tagged_signed KArgTag A.

Definition non_ctrl_token (x : sk_token) : Prop :=
  match x with
  | tag_tok _ => False
  | _ => True
  end.

Definition graph_pos_app (A B : carrier) : sk_token -> Prop :=
  fun x =>
    match x with
    | tag_tok _ => False
    | _ => exists a, spos A (edge_tok a x) /\ Forall (fun y => spos B y) a
    end.

Definition graph_app (A B : carrier) : carrier := carrier_from_pos (graph_pos_app A B).

Definition hybrid_app (A B : carrier) : carrier :=
  signed_if (spos A (tag_tok SimTag)) (@signed_top sk_token)
    (signed_if (spos A (tag_tok NegTag)) (signed_neg B)
      (signed_if (spos A (tag_tok JoinTag)) (join_pending B)
        (signed_if (spos A (tag_tok JoinArgTag))
           (signed_join (untag_signed A) B)
           (signed_if (spos A (tag_tok KTag)) (k_pending B)
             (signed_if (spos A (tag_tok KArgTag)) (untag_signed A)
               (graph_app A B)))))).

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

Theorem hybrid_app_k_stage : forall A, hybrid_app k_code A = k_pending A.
Proof.
  intro A.
  unfold hybrid_app, k_code.
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_true.
  - reflexivity.
  - apply tagged_active.
Qed.

Theorem hybrid_app_k_pending : forall A B, hybrid_app (k_pending A) B = A.
Proof.
  intros A B.
  unfold hybrid_app, k_pending.
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
  rewrite signed_if_false.
  2: { apply tagged_inactive. discriminate. }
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

Theorem hybrid_app_k_law : k_comb_law_at hybrid_app k_code.
Proof.
  intros A B.
  rewrite hybrid_app_k_stage.
  apply hybrid_app_k_pending.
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

Theorem sim_map_row_representable : exists A : carrier, forall B : carrier, hybrid_app sim_code B = signed_join A B.
Proof.
  exists signed_top.
  intro B.
  rewrite hybrid_app_sim_code.
  symmetry.
  apply signed_join_top_left.
Qed.

Theorem neg_map_not_row_representable :
  ~ exists A : carrier, forall B : carrier, hybrid_app neg_code B = signed_join A B.
Proof.
  intros [A HA].
  pose proof (HA signed_zero) as Hz.
  rewrite hybrid_app_neg_code in Hz.
  rewrite signed_join_zero_right in Hz.
  assert (A = signed_top) as Htop.
  { rewrite <- Hz. apply signed_ext. intro t. reflexivity. }
  pose proof (HA signed_top) as Ht.
  rewrite hybrid_app_neg_code in Ht.
  rewrite Htop in Ht.
  rewrite signed_join_top_left in Ht.
  pose proof (signed_top_neq_zero (inhabits (tag_tok SimTag))) as Hneq.
  apply Hneq.
  symmetry.
  exact Ht.
Qed.

Lemma sim_code_not_in_left_join_image : forall A, hybrid_app join_code A <> sim_code.
Proof.
  intros A H.
  rewrite hybrid_app_join_stage in H.
  assert (~ spos (join_pending A) (tag_tok SimTag)) as Hleft.
  { apply tagged_inactive. discriminate. }
  assert (spos sim_code (tag_tok SimTag)) as Hright.
  { apply tagged_active. }
  rewrite <- H in Hright.
  exact (Hleft Hright).
Qed.

Lemma neg_code_not_in_left_join_image : forall A, hybrid_app join_code A <> neg_code.
Proof.
  intros A H.
  rewrite hybrid_app_join_stage in H.
  assert (~ spos (join_pending A) (tag_tok NegTag)) as Hleft.
  { apply tagged_inactive. discriminate. }
  assert (spos neg_code (tag_tok NegTag)) as Hright.
  { apply tagged_active. }
  rewrite <- H in Hright.
  exact (Hleft Hright).
Qed.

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
    Forall non_ctrl_token c ->
    Forall B d ->
    Forall C q ->
    Forall (graph_pos_app (carrier_from_pos B) (carrier_from_pos C)) c.
Proof.
  intros c d q B C Htrace.
  induction Htrace; intros Hsafe HB HQ.
  - constructor.
  - inversion Hsafe as [|y' ys' Hysafe Hsafe_tail]; subst.
    inversion HB as [|d0 ds HBhead HBtail]; subst.
    apply Forall_app_split in HQ as [HCb HCq].
    constructor.
    + destruct y as [tag | u | a x].
      * inversion Hysafe.
      * exists b.
        split.
        -- exact HBhead.
        -- exact HCb.
      * exists b.
        split.
        -- exact HBhead.
        -- exact HCb.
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
  - destruct y as [tag | u | a x].
    + simpl in Hy.
      contradiction.
    + simpl in Hy.
      destruct Hy as [b [HBy HCb]].
      exists (edge_tok b (lift_tok u) :: d), (b ++ q).
      split.
      * apply s_trace_cons.
        exact Htrace.
      * split.
        -- constructor.
           ++ exact HBy.
           ++ exact HBd.
        -- apply Forall_app_join; assumption.
    + simpl in Hy.
      destruct Hy as [b [HBy HCb]].
      exists (edge_tok b (edge_tok a x) :: d), (b ++ q).
      split.
      * apply s_trace_cons.
        exact Htrace.
      * split.
        -- constructor.
           ++ exact HBy.
           ++ exact HBd.
        -- apply Forall_app_join; assumption.
Qed.

Definition graph_s_pos : sk_token -> Prop :=
  fun t =>
    exists a c d q w,
      Forall non_ctrl_token c /\
      s_trace c d q /\
      t = edge_tok [edge_tok a (edge_tok c w)] (edge_tok d (edge_tok (a ++ q) w)).

Definition s_code : carrier := carrier_from_pos graph_s_pos.

Definition ctrl_free (A : carrier) : Prop := forall tag, ~ spos A (tag_tok tag).

Lemma graph_pos_app_non_ctrl :
  forall A B t,
    graph_pos_app A B t ->
    non_ctrl_token t.
Proof.
  intros A B t H.
  destruct t as [tag | u | a x]; simpl in *; tauto.
Qed.

Lemma Forall_graph_pos_app_non_ctrl :
  forall A B l,
    Forall (graph_pos_app A B) l ->
    Forall non_ctrl_token l.
Proof.
  intros A B l Hl.
  induction Hl.
  - constructor.
  - constructor.
    + eapply graph_pos_app_non_ctrl. exact H.
    + exact IHHl.
Qed.

Lemma graph_app_ctrl_free : forall A B, ctrl_free (graph_app A B).
Proof.
  intros A B tag Htag.
  unfold graph_app, carrier_from_pos, graph_pos_app in Htag.
  simpl in Htag.
  exact Htag.
Qed.

Lemma ctrl_free_graph_s : ctrl_free s_code.
Proof.
  intros tag Htag.
  unfold s_code, carrier_from_pos, graph_s_pos in Htag.
  destruct Htag as [a [c [d [q [w [_ [_ Ht]]]]]]].
  discriminate.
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
  rewrite signed_if_false.
  2: { apply Hfree. }
  rewrite signed_if_false.
  2: { apply Hfree. }
  reflexivity.
Qed.

Lemma graph_app_s_law_nonctrl :
  forall A B C z,
    graph_pos_app (graph_app (graph_app s_code A) B) C z <->
    graph_pos_app (graph_app A C) (graph_app B C) z.
Proof.
  intros A B C z.
  destruct z as [tag | u | a1 x].
  - tauto.
  - split.
    + intros [qtot [Hlhs HCtot]].
      destruct Hlhs as [d [Hmid HBd]].
      destruct Hmid as [a0 [Hs HA0]].
      unfold s_code, carrier_from_pos, graph_s_pos in Hs.
      destruct Hs as [a [c [d0 [q [w [Hsafe [Htrace Heq]]]]]]].
      inversion Heq; subst.
      pose proof (Forall_inv HA0) as HAu.
      apply Forall_app_split in HCtot as [HCa HCq].
      exists c.
      split.
      * exists a.
        split.
        -- exact HAu.
        -- exact HCa.
      * eapply s_trace_sound; eauto.
    + intros [c [HAc Hbc]].
      destruct HAc as [a [HAu HCa]].
      pose proof (Forall_graph_pos_app_non_ctrl
                    (carrier_from_pos (fun t => spos B t))
                    (carrier_from_pos (fun t => spos C t)) c Hbc)
        as Hsafe.
      pose proof (s_trace_complete c (fun t => spos B t) (fun t => spos C t) Hbc)
        as [d [q [Htrace [HBd HCq]]]].
      exists (a ++ q).
      split.
      * exists d.
        split.
        -- exists [edge_tok a (edge_tok c (lift_tok u))].
           split.
           ++ unfold s_code, carrier_from_pos, graph_pos_app, graph_s_pos.
              exists a.
              exists c.
              exists d.
              exists q.
              exists (lift_tok u).
              split.
              ** exact Hsafe.
              ** split.
                 --- exact Htrace.
                 --- reflexivity.
           ++ constructor.
              ** exact HAu.
              ** constructor.
        -- exact HBd.
      * apply Forall_app_join; assumption.
  - split.
    + intros [qtot [Hlhs HCtot]].
      destruct Hlhs as [d [Hmid HBd]].
      destruct Hmid as [a0 [Hs HA0]].
      unfold s_code, carrier_from_pos, graph_s_pos in Hs.
      destruct Hs as [a [c [d0 [q [w [Hsafe [Htrace Heq]]]]]]].
      inversion Heq; subst.
      pose proof (Forall_inv HA0) as HAu.
      apply Forall_app_split in HCtot as [HCa HCq].
      exists c.
      split.
      * exists a.
        split.
        -- exact HAu.
        -- exact HCa.
      * eapply s_trace_sound; eauto.
    + intros [c [HAc Hbc]].
      destruct HAc as [a [HAu HCa]].
      pose proof (Forall_graph_pos_app_non_ctrl
                    (carrier_from_pos (fun t => spos B t))
                    (carrier_from_pos (fun t => spos C t)) c Hbc)
        as Hsafe.
      pose proof (s_trace_complete c (fun t => spos B t) (fun t => spos C t) Hbc)
        as [d [q [Htrace [HBd HCq]]]].
      exists (a ++ q).
      split.
      * exists d.
        split.
        -- exists [edge_tok a (edge_tok c (edge_tok a1 x))].
           split.
           ++ unfold s_code, carrier_from_pos, graph_pos_app, graph_s_pos.
              exists a.
              exists c.
              exists d.
              exists q.
              exists (edge_tok a1 x).
              split.
              ** exact Hsafe.
              ** split.
                 --- exact Htrace.
                 --- reflexivity.
           ++ constructor.
              ** exact HAu.
              ** constructor.
        -- exact HBd.
      * apply Forall_app_join; assumption.
Qed.

Theorem graph_app_s_law : s_comb_law_at graph_app s_code.
Proof.
  intros A B C.
  apply signed_ext.
  intro z.
  change (graph_pos_app (graph_app (graph_app s_code A) B) C z <->
          graph_pos_app (graph_app A C) (graph_app B C) z).
  apply graph_app_s_law_nonctrl.
Qed.

Theorem hybrid_app_s_law_on_ctrl_free :
  forall A B C,
    ctrl_free A ->
    ctrl_free B ->
    hybrid_app (hybrid_app (hybrid_app s_code A) B) C =
    hybrid_app (hybrid_app A C) (hybrid_app B C).
Proof.
  intros A B C HA HB.
  rewrite (hybrid_app_graph_fallback s_code A ctrl_free_graph_s).
  rewrite (hybrid_app_graph_fallback (graph_app s_code A) B (graph_app_ctrl_free s_code A)).
  rewrite (hybrid_app_graph_fallback (graph_app (graph_app s_code A) B) C
             (graph_app_ctrl_free (graph_app s_code A) B)).
  rewrite (hybrid_app_graph_fallback A C HA).
  rewrite (hybrid_app_graph_fallback B C HB).
  rewrite (hybrid_app_graph_fallback (graph_app A C) (graph_app B C)
             (graph_app_ctrl_free A C)).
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

Theorem no_hybrid_app_unary_reifier :
  forall reify : (carrier -> carrier) -> carrier,
    ~ (forall f x, hybrid_app (reify f) x = f x).
Proof.
  intros reify.
  exact (@no_signed_unary_reifier sk_token (inhabits (tag_tok SimTag))
           hybrid_app reify).
Qed.

Corollary no_hybrid_app_reflexive_domain_recipe :
  ~ exists reify : (carrier -> carrier) -> carrier,
      forall f x, hybrid_app (reify f) x = f x.
Proof.
  intros [reify Hreify].
  exact (no_hybrid_app_unary_reifier reify Hreify).
Qed.

Section WithUnaryReifier.

Context (reify : (carrier -> carrier) -> carrier).

Hypothesis reify_spec : forall f x, hybrid_app (reify f) x = f x.

Definition reified_s_code : carrier :=
  reify (fun x =>
    reify (fun y =>
      reify (fun z => hybrid_app (hybrid_app x z) (hybrid_app y z)))).

Lemma hybrid_app_reified_s_law : s_comb_law_at hybrid_app reified_s_code.
Proof.
  intros x y z.
  unfold reified_s_code.
  rewrite reify_spec.
  rewrite reify_spec.
  rewrite reify_spec.
  reflexivity.
Qed.

Theorem hybrid_app_graph_domain_sk_presentation_via_reify :
  @graph_domain_sk_presentation carrier hybrid_app signed_join signed_neg
    signed_zero signed_top join_code neg_code sim_code reified_s_code k_code.
Proof.
  constructor.
  - exact signed_boolean_domain_laws.
  - exact hybrid_app_representable_boolean_ops.
  - exact hybrid_app_reified_s_law.
  - exact hybrid_app_k_law.
Qed.

Theorem hybrid_app_gives_polin_sk_via_reify :
  applicative_polin_sk_axioms carrier hybrid_app join_code neg_code sim_code
    signed_zero reified_s_code k_code.
Proof.
  exact (@graph_domain_sk_presentation_gives_polin_sk
           carrier hybrid_app signed_join signed_neg signed_zero signed_top
           join_code neg_code sim_code reified_s_code k_code
           hybrid_app_graph_domain_sk_presentation_via_reify).
Qed.

End WithUnaryReifier.