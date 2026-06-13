(* Stage R mechanization, part 2: parallel reduction with the conditional
   rules, over abstract head- and oracle-interfaces, and the three
   preservation lemmas (reflexivity, lifting, substitutivity).

   The rule heads (the reduction-graph elements of the two zero-terms m2,
   m3) and the oracle equivalence are abstracted as a section interface.
   Part 4 will discharge the interface for the concrete construction.

   No axioms, no Admitted. *)

Require Import StageR_Terms.
From Stdlib Require Import Arith Lia.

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

End ParReduction.
