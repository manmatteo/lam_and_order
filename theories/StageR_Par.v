(* Stage R mechanization, parts 2-3: parallel reduction with the two
   conditional rules and its DIAMOND PROPERTY (hence confluence), over an
   abstract head/oracle interface.

   Contents:
     - parallel reduction [par] for lambda-beta + the rules
         (B) m3 M N P => P         when M ~ N
         (C) m2 M N P => m3 M P P   when M ~ N
       with the oracle [sim] abstract;
     - preservation: reflexivity, lifting, substitution (par_lift,
       par_subst);
     - clean inversion of a step out of an app3-redex (app3_inv), proved
       from the zero-term structural facts (heads are not abstractions and
       not applicative prefixes of heads);
     - the diamond property (Theorem [diamond]), by strong induction on
       term size: every pair of overlapping parallel steps is reconciled
       (congruence/congruence, beta/congruence, beta/beta, rule/congruence,
       rule/rule), via par_subst for beta and fire-invariance of the
       oracle for the rules.

   The interface (closedness of heads under lift/subst; sim an equivalence
   refined by par and stable under lift/subst; the zero-term structural
   facts; closure and disjointness of the head sets) is collected as
   section Variables/Hypotheses.  Discharging it for concrete heads
   m2 := Theta_3, m3 := Theta_4, and tying the oracle knot by
   stratification, is the remaining Stage-R work (part 4).

   Verified axiom-free: [Print Assumptions diamond] is "closed under the
   global context".  No axioms, no Admitted. *)

Require Import StageR_Terms.
From Stdlib Require Import Arith Lia.

Fixpoint tsize (t : term) : nat :=
  match t with
  | Var _ => 1
  | Lam b => S (tsize b)
  | App s u => S (tsize s + tsize u)
  end.

Section ParReduction.

  (* ----- Head interface ----- *)
  (* isG3 p : p is an element of the reduction graph of m3 (a "B-head").
     isG2 p : p is an element of the reduction graph of m2 (a "C-head").
     m3tm   : the closed term m3 itself (the result template of rule C). *)
  Variable isG2 isG3 : term -> Prop.
  Variable m3tm : term.

  (* Heads and m3 are closed: unaffected by lift and subst. *)
  Hypothesis G2_lift  : forall p, isG2 p -> forall d k, lift d k p = p.
  Hypothesis G3_lift  : forall p, isG3 p -> forall d k, lift d k p = p.
  Hypothesis m3_lift  : forall d k, lift d k m3tm = m3tm.
  Hypothesis G2_subst : forall p, isG2 p -> forall k u, subst p k u = p.
  Hypothesis G3_subst : forall p, isG3 p -> forall k u, subst p k u = p.
  Hypothesis m3_subst : forall k u, subst m3tm k u = m3tm.

  (* ----- Oracle interface ----- *)
  Variable sim : term -> term -> Prop.
  Hypothesis sim_refl  : forall x, sim x x.
  Hypothesis sim_sym   : forall x y, sim x y -> sim y x.
  Hypothesis sim_trans : forall x y z, sim x y -> sim y z -> sim x z.
  Hypothesis sim_lift  : forall x y d k, sim x y -> sim (lift d k x) (lift d k y).
  Hypothesis sim_subst : forall x y k u, sim x y -> sim (subst x k u) (subst y k u).

  (* Notation for triple application  p M N P  =  ((p M) N) P. *)
  Notation app3 p M N P := (App (App (App p M) N) P).

  (* ----- Parallel reduction ----- *)
  Inductive par : term -> term -> Prop :=
  | par_var : forall n, par (Var n) (Var n)
  | par_lam : forall a a', par a a' -> par (Lam a) (Lam a')
  | par_app : forall s s' u u',
      par s s' -> par u u' -> par (App s u) (App s' u')
  | par_beta : forall a a' u u',
      par a a' -> par u u' -> par (App (Lam a) u) (subst a' 0 u')
  | par_B : forall p M N P P',
      isG3 p -> sim M N -> par P P' ->
      par (app3 p M N P) P'
  | par_C : forall p M M' N P P',
      isG2 p -> sim M N -> par M M' -> par P P' ->
      par (app3 p M N P) (app3 m3tm M' P' P').

  Hint Constructors par : core.

  (* ----- Reflexivity ----- *)
  Lemma par_refl : forall t, par t t.
  Proof.
    induction t.
    - apply par_var.
    - apply par_lam; assumption.
    - apply par_app; assumption.
  Qed.

  (* ----- Lifting preserves parallel reduction ----- *)
  Lemma par_lift : forall t t',
      par t t' -> forall d k, par (lift d k t) (lift d k t').
  Proof.
    intros t t' H.
    induction H; intros d k; cbn [lift].
    - apply par_refl.
    - apply par_lam; auto.
    - apply par_app; auto.
    - (* beta *)
      replace (lift d k (subst a' 0 u'))
        with (subst (lift d (S k) a') 0 (lift d k u')).
      + apply par_beta; auto.
      + rewrite (lift_subst_high a' u' d k 0) by lia.
        rewrite Nat.sub_0_r. reflexivity.
    - (* B *)
      rewrite (G3_lift p H d k).
      apply par_B with (N := lift d k N).
      + exact H.
      + apply sim_lift; exact H0.
      + apply IHpar.
    - (* C *)
      rewrite (G2_lift p H d k).
      rewrite (m3_lift d k).
      apply par_C.
      + exact H.
      + apply sim_lift; exact H0.
      + apply IHpar1.
      + apply IHpar2.
  Qed.

  (* ----- Substitution preserves parallel reduction ----- *)
  Lemma par_subst : forall t t',
      par t t' ->
      forall w w' k, par w w' -> par (subst t k w) (subst t' k w').
  Proof.
    intros t t' H.
    induction H; intros w w' k Hw; cbn [subst].
    - (* var *)
      destruct (Nat.ltb_spec n k).
      + apply par_var.
      + destruct (Nat.eqb_spec n k).
        * apply par_lift; exact Hw.
        * apply par_var.
    - apply par_lam; auto.
    - apply par_app; auto.
    - (* beta *)
      replace (subst (subst a' 0 u') k w')
        with (subst (subst a' (S k) w') 0 (subst u' k w')).
      + apply par_beta.
        * apply IHpar1; exact Hw.
        * apply IHpar2; exact Hw.
      + rewrite (subst_subst a' u' w' 0 k) by lia.
        rewrite Nat.sub_0_r. reflexivity.
    - (* B *)
      rewrite (G3_subst p H k w).
      apply par_B with (N := subst N k w).
      + exact H.
      + apply sim_subst; exact H0.
      + apply IHpar; exact Hw.
    - (* C *)
      rewrite (G2_subst p H k w).
      rewrite (m3_subst k w').
      apply par_C.
      + exact H.
      + apply sim_subst; exact H0.
      + apply IHpar1; exact Hw.
      + apply IHpar2; exact Hw.
  Qed.

  (* ================= DIAMOND PROPERTY / CONFLUENCE ================= *)

  (* Additional interface needed for confluence (zero-term combinatorics
     and oracle refinement); to be discharged for concrete heads. *)
  Hypothesis par_in_sim : forall x y, par x y -> sim x y.
  Definition isHead (p : term) : Prop := isG2 p \/ isG3 p.
  Hypothesis HLam  : forall a, ~ isHead (Lam a).
  Hypothesis Hpre1 : forall q a, isHead q -> ~ isHead (App q a).
  Hypothesis Hpre2 : forall q a b, isHead q -> ~ isHead (App (App q a) b).
  Hypothesis G2_par : forall p p', isG2 p -> par p p' -> isG2 p'.
  Hypothesis G3_par : forall p p', isG3 p -> par p p' -> isG3 p'.
  Hypothesis G23_disjoint : forall p, isG2 p -> isG3 p -> False.

  Lemma fire_inv : forall A A' B B',
      par A A' -> par B B' -> sim A B -> sim A' B'.
  Proof.
    intros A A' B B' HA HB HS.
    apply (sim_trans A' B B').
    - apply (sim_trans A' A B).
      + apply sim_sym, par_in_sim; exact HA.
      + exact HS.
    - apply par_in_sim; exact HB.
  Qed.

  Lemma par_app3_m3 : forall A A' B B',
      par A A' -> par B B' ->
      par (app3 m3tm A B B) (app3 m3tm A' B' B').
  Proof.
    intros A A' B B' HA HB.
    apply par_app; [ apply par_app; [ apply par_app | ] | ].
    - apply par_refl.
    - exact HA.
    - exact HB.
    - exact HB.
  Qed.

  Lemma G2_isHead : forall p, isG2 p -> isHead p.
  Proof. intros p H; left; exact H. Qed.
  Lemma G3_isHead : forall p, isG3 p -> isHead p.
  Proof. intros p H; right; exact H. Qed.

  Ltac kill_pre :=
    exfalso;
    match goal with
    | Hp : isHead (App (App ?q ?a) ?b), Hq : isG3 ?q |- _ =>
        apply (Hpre2 q a b (G3_isHead q Hq) Hp)
    | Hp : isHead (App (App ?q ?a) ?b), Hq : isG2 ?q |- _ =>
        apply (Hpre2 q a b (G2_isHead q Hq) Hp)
    | Hp : isHead (App ?q ?a), Hq : isG3 ?q |- _ =>
        apply (Hpre1 q a (G3_isHead q Hq) Hp)
    | Hp : isHead (App ?q ?a), Hq : isG2 ?q |- _ =>
        apply (Hpre1 q a (G2_isHead q Hq) Hp)
    end.

  (* Clean inversion for a parallel step out of an app3-redex. *)
  Lemma app3_inv : forall p M N P X,
      isHead p ->
      par (app3 p M N P) X ->
         (exists p' M' N' P',
             X = app3 p' M' N' P'
             /\ par p p' /\ par M M' /\ par N N' /\ par P P')
      \/ (isG3 p /\ sim M N /\ exists P', X = P' /\ par P P')
      \/ (isG2 p /\ sim M N /\ exists M' P',
             X = app3 m3tm M' P' P' /\ par M M' /\ par P P').
  Proof.
    intros p M N P X Hp H.
    inversion H; subst.
    - (* outer par_app *)
      match goal with
      | Hs : par (App (App p M) N) ?S |- _ => rename Hs into Hmid
      end.
      match goal with
      | Hu : par P ?U |- _ => rename Hu into HP
      end.
      inversion Hmid; subst.
      + match goal with
        | Hg : par (App p M) ?G |- _ => rename Hg into Hg2
        end.
        match goal with
        | Hn : par N ?Nn |- _ => rename Hn into HN
        end.
        inversion Hg2; subst.
        * left.
          match goal with
          | Hpp : par p ?P', HM : par M ?M' |- _ => exists P', M'
          end.
          do 2 eexists. repeat split; eassumption.
        * exfalso; eapply HLam; exact Hp.
        * kill_pre.
        * kill_pre.
      + kill_pre.
      + kill_pre.
    - right; left.
      split; [assumption | split; [assumption | ] ].
      eexists; split; [reflexivity | assumption].
    - right; right.
      split; [assumption | split; [assumption | ] ].
      do 2 eexists; split; [reflexivity | split; assumption].
  Qed.

  Ltac smaller := unfold Wf_nat.ltof; cbn [tsize]; lia.

  Theorem diamond : forall M N1 N2,
      par M N1 -> par M N2 -> exists N3, par N1 N3 /\ par N2 N3.
  Proof.
    intro M.
    induction M as [M IHM]
      using (well_founded_induction (Wf_nat.well_founded_ltof term tsize)).
    intros N1 N2 H1 H2.
    pose proof H1 as G1. pose proof H2 as G2.
    destruct M as [n | a | f c].
    - (* Var *)
      inversion H1; subst; inversion H2; subst.
      exists (Var n); split; apply par_refl.
    - (* Lam a *)
      inversion H1 as [ | a0 a1 Ha1 | | | | ]; subst.
      inversion H2 as [ | a0' a2 Ha2 | | | | ]; subst.
      destruct (IHM a ltac:(smaller) _ _ Ha1 Ha2) as [a3 [Hl Hr]].
      exists (Lam a3); split; apply par_lam; assumption.
    - (* App f c *)
      inversion H1 as
        [ | | s s' u u' Hs Hu
          | a a' u u' Ha Hu
          | p M0 N0 P0 P0' Hp Hsm HP0
          | p M0 M0' N0 P0 P0' Hp Hsm HM0 HP0 ]; subst.
      + (* H1 = par_app *)
        inversion H2 as
          [ | | s2 s2' u2 u2' Hs2 Hu2
            | a2 a2' u2 u2' Ha2 Hu2
            | q Mb Nb Pb Pb' Hq Hsmb HPb
            | q Mb Mb' Nb Pb Pb' Hq Hsmb HMb HPb ]; subst.
        * (* both par_app *)
          destruct (IHM f ltac:(smaller) _ _ Hs Hs2) as [f3 [Hf3l Hf3r]].
          destruct (IHM c ltac:(smaller) _ _ Hu Hu2) as [c3 [Hc3l Hc3r]].
          exists (App f3 c3); split; apply par_app; assumption.
        * (* H1 app, H2 beta : f = Lam a2 *)
          inversion Hs as [ | aa sbody Hsbody | | | | ]; subst.
          destruct (IHM a2 ltac:(smaller) _ _ Hsbody Ha2) as [ac [Hacl Hacr]].
          destruct (IHM c ltac:(smaller) _ _ Hu Hu2) as [cc [Hccl Hccr]].
          exists (subst ac 0 cc); split.
          -- apply par_beta; assumption.
          -- apply par_subst with (k := 0); assumption.
        * (* H1 app, H2 par_B *)
          apply app3_inv in G1; [ | now apply G3_isHead ].
          destruct G1 as
            [ (q' & Mb' & Nb' & Pc0 & Eq & Hqq & HMbb & HNbb & HcP)
            | [ (Hg3 & Hsx & Pc0 & Eq & HcP)
              | (Hg2 & Hsx & Mb' & Pc0 & Eq & HMbb & HcP) ] ].
          -- destruct (IHM c ltac:(smaller) _ _ HcP HPb) as [Pc [Hl Hr]].
             exists Pc; split.
             ++ rewrite Eq. apply par_B with (N := Nb').
                ** apply (G3_par q q'); assumption.
                ** eapply fire_inv; eauto.
                ** exact Hl.
             ++ exact Hr.
          -- destruct (IHM c ltac:(smaller) _ _ HcP HPb) as [Pc [Hl Hr]].
             exists Pc; split; [ rewrite Eq; exact Hl | exact Hr ].
          -- exfalso; eapply G23_disjoint; eassumption.
        * (* H1 app, H2 par_C *)
          apply app3_inv in G1; [ | now apply G2_isHead ].
          destruct G1 as
            [ (q' & Mb'' & Nb' & Pc0 & Eq & Hqq & HMbb & HNbb & HcP)
            | [ (Hg3 & Hsx & Pc0 & Eq & HcP)
              | (Hg2 & Hsx & Mb'' & Pc0 & Eq & HMbb & HcP) ] ].
          -- destruct (IHM Mb ltac:(smaller) _ _ HMbb HMb) as [Mc [HMl HMr]].
             destruct (IHM c ltac:(smaller) _ _ HcP HPb) as [Pc [HPl HPr]].
             exists (app3 m3tm Mc Pc Pc); split.
             ++ rewrite Eq. apply par_C with (N := Nb').
                ** apply (G2_par q q'); assumption.
                ** eapply fire_inv; eauto.
                ** exact HMl.
                ** exact HPl.
             ++ apply par_app3_m3; assumption.
          -- exfalso; eapply G23_disjoint; eassumption.
          -- destruct (IHM Mb ltac:(smaller) _ _ HMbb HMb) as [Mc [HMl HMr]].
             destruct (IHM c ltac:(smaller) _ _ HcP HPb) as [Pc [HPl HPr]].
             exists (app3 m3tm Mc Pc Pc); split.
             ++ rewrite Eq. apply par_app3_m3; assumption.
             ++ apply par_app3_m3; assumption.
      + (* H1 = par_beta : f = Lam a, N1 = subst a' 0 u' *)
        inversion H2 as
          [ | | s2 s2' u2 u2' Hs2 Hu2
            | a2 a2' u2 u2' Ha2 Hu2
            | q Mb Nb Pb Pb' Hq Hsmb HPb
            | q Mb Mb' Nb Pb Pb' Hq Hsmb HMb HPb ]; subst.
        * (* H1 beta, H2 app *)
          inversion Hs2 as [ | aa sbody Hsbody | | | | ]; subst.
          destruct (IHM a ltac:(smaller) _ _ Ha Hsbody) as [ac [Hacl Hacr]].
          destruct (IHM c ltac:(smaller) _ _ Hu Hu2) as [cc [Hccl Hccr]].
          exists (subst ac 0 cc); split.
          -- apply par_subst with (k := 0); assumption.
          -- apply par_beta; assumption.
        * (* both beta *)
          destruct (IHM a ltac:(smaller) _ _ Ha Ha2) as [ac [Hacl Hacr]].
          destruct (IHM c ltac:(smaller) _ _ Hu Hu2) as [cc [Hccl Hccr]].
          exists (subst ac 0 cc); split;
            apply par_subst with (k := 0); assumption.
      + (* H1 = par_B : f = App(App p M0)N0, isG3 p, N1 = P0' *)
        apply app3_inv in G2; [ | now apply G3_isHead ].
        destruct G2 as
          [ (q' & Mb' & Nb' & Pc0 & Eq & Hqq & HMbb & HNbb & HcP)
          | [ (Hg3 & Hsx & Pc0 & Eq & HcP)
            | (Hg2 & Hsx & Mb' & Pc0 & Eq & HMbb & HcP) ] ].
        * destruct (IHM c ltac:(smaller) _ _ HP0 HcP) as [Pc [Hl Hr]].
          exists Pc; split.
          -- exact Hl.
          -- rewrite Eq. apply par_B with (N := Nb').
             ++ apply (G3_par p q'); assumption.
             ++ eapply fire_inv; eauto.
             ++ exact Hr.
        * destruct (IHM c ltac:(smaller) _ _ HP0 HcP) as [Pc [Hl Hr]].
          exists Pc; split; [ exact Hl | rewrite Eq; exact Hr ].
        * exfalso; eapply G23_disjoint; eassumption.
      + (* H1 = par_C : f = App(App p M0)N0, isG2 p,
           N1 = app3 m3tm M0' P0' P0' *)
        apply app3_inv in G2; [ | now apply G2_isHead ].
        destruct G2 as
          [ (q' & Mb'' & Nb' & Pc0 & Eq & Hqq & HMbb & HNbb & HcP)
          | [ (Hg3 & Hsx & Pc0 & Eq & HcP)
            | (Hg2 & Hsx & Mb'' & Pc0 & Eq & HMbb & HcP) ] ].
        * destruct (IHM M0 ltac:(smaller) _ _ HM0 HMbb) as [Mc [HMl HMr]].
          destruct (IHM c ltac:(smaller) _ _ HP0 HcP) as [Pc [HPl HPr]].
          exists (app3 m3tm Mc Pc Pc); split.
          -- apply par_app3_m3; assumption.
          -- rewrite Eq. apply par_C with (N := Nb').
             ++ apply (G2_par p q'); assumption.
             ++ eapply fire_inv; eauto.
             ++ exact HMr.
             ++ exact HPr.
        * exfalso; eapply G23_disjoint; eassumption.
        * destruct (IHM M0 ltac:(smaller) _ _ HM0 HMbb) as [Mc [HMl HMr]].
          destruct (IHM c ltac:(smaller) _ _ HP0 HcP) as [Pc [HPl HPr]].
          exists (app3 m3tm Mc Pc Pc); split.
          -- apply par_app3_m3; assumption.
          -- rewrite Eq. apply par_app3_m3; assumption.
  Qed.

End ParReduction.
