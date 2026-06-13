(* Stage R mechanization, part 1: de Bruijn terms and the substitution
   calculus.  No axioms, no Admitted.

   Conventions:
     lift d k t   : add d to every variable index >= k
     subst t k u  : replace variable k by (lift k 0 u), decrement
                    variables > k

   All reductions use [cbn [lift subst]], which delta-unfolds only [lift]
   and [subst] and so keeps [Nat.leb], [Nat.ltb], [Nat.eqb] as opaque
   applications.  This avoids [simpl] rewriting e.g. [Nat.leb (S k) n] into
   a [match n with ...], which would defeat the comparison-splitting
   tactic below.                                                          *)

From Stdlib Require Import Arith Lia.

Inductive term : Type :=
| Var : nat -> term
| Lam : term -> term
| App : term -> term -> term.

Fixpoint lift (d k : nat) (t : term) : term :=
  match t with
  | Var n => Var (if k <=? n then d + n else n)
  | Lam b => Lam (lift d (S k) b)
  | App s u => App (lift d k s) (lift d k u)
  end.

Fixpoint subst (t : term) (k : nat) (u : term) : term :=
  match t with
  | Var n =>
      if n <? k then Var n
      else if n =? k then lift k 0 u
      else Var (Nat.pred n)
  | Lam b => Lam (subst b (S k) u)
  | App s v => App (subst s k u) (subst v k u)
  end.

(* Split every comparison appearing in the goal, then settle each leaf:
   reflexivity, contradiction from arithmetic, or successor/pred algebra. *)
Ltac vcrush :=
  repeat (cbn [lift subst];
          match goal with
          | |- context [Nat.leb ?a ?b] => destruct (Nat.leb_spec a b)
          | |- context [Nat.ltb ?a ?b] => destruct (Nat.ltb_spec a b)
          | |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b)
          end);
  cbn [lift subst];
  try reflexivity;
  try (exfalso; lia);
  try (f_equal; lia);
  try lia.

Lemma lift_0 : forall t k, lift 0 k t = t.
Proof.
  induction t; intros k; cbn [lift subst].
  - vcrush.
  - now rewrite IHt.
  - now rewrite IHt1, IHt2.
Qed.

(* Merging two lifts when the second position lies in the gap. *)
Lemma lift_merge : forall t d d' k k',
  k <= k' <= k + d ->
  lift d' k' (lift d k t) = lift (d' + d) k t.
Proof.
  induction t; intros d d' k k' Hk; cbn [lift subst].
  - vcrush.
  - rewrite IHt by lia. reflexivity.
  - rewrite IHt1 by lia. rewrite IHt2 by lia. reflexivity.
Qed.

(* Commuting two lifts at independent positions. *)
Lemma lift_commute : forall t d d' k k',
  k' <= k ->
  lift d' k' (lift d k t) = lift d (d' + k) (lift d' k' t).
Proof.
  induction t; intros d d' k k' Hk; cbn [lift subst].
  - vcrush.
  - rewrite IHt by lia. do 2 f_equal. lia.
  - rewrite IHt1 by lia. rewrite IHt2 by lia. reflexivity.
Qed.

(* Substituting at a position created by a lift cancels one unit. *)
Lemma subst_lift_cancel : forall t u d k k',
  k <= k' <= k + d ->
  subst (lift (S d) k t) k' u = lift d k t.
Proof.
  induction t; intros u d k k' Hk; cbn [lift subst].
  - vcrush.
  - rewrite IHt by lia. reflexivity.
  - rewrite IHt1 by lia. rewrite IHt2 by lia. reflexivity.
Qed.

(* Lifting below the substitution position. *)
Lemma lift_subst_low : forall t u d k k',
  k' <= k ->
  lift d k' (subst t k u) = subst (lift d k' t) (d + k) u.
Proof.
  induction t; intros u d k k' Hk; cbn [lift subst].
  - destruct (Nat.ltb_spec n k).
    + vcrush.
    + destruct (Nat.eqb_spec n k).
      * subst n. vcrush.
        rewrite (lift_merge u k d 0 k') by lia.
        f_equal; f_equal; lia.
      * vcrush.
  - rewrite IHt by lia.
    do 2 f_equal; lia.
  - rewrite IHt1 by lia. rewrite IHt2 by lia. reflexivity.
Qed.

(* Lifting above the substitution position. *)
Lemma lift_subst_high : forall t u d k j,
  j <= k ->
  lift d k (subst t j u) = subst (lift d (S k) t) j (lift d (k - j) u).
Proof.
  induction t; intros u d k j Hk; cbn [lift subst].
  - destruct (Nat.ltb_spec n j).
    + vcrush.
    + destruct (Nat.eqb_spec n j).
      * subst n. vcrush.
        rewrite (lift_commute u d j (k - j) 0) by lia.
        f_equal; f_equal; lia.
      * vcrush.
  - rewrite IHt by lia.
    do 2 f_equal; lia.
  - rewrite IHt1 by lia. rewrite IHt2 by lia. reflexivity.
Qed.

(* Substituting above a lift. *)
Lemma subst_lift_comm : forall t v d m k,
  m <= k ->
  subst (lift d m t) (k + d) v = lift d m (subst t k v).
Proof.
  induction t; intros v d m k Hk; cbn [lift subst].
  - destruct (Nat.ltb_spec n k).
    + vcrush.
    + destruct (Nat.eqb_spec n k).
      * subst n. vcrush.
        rewrite (lift_merge v k d 0 m) by lia.
        f_equal; lia.
      * vcrush.
  - replace (S (k + d)) with (S k + d) by lia.
    rewrite IHt by lia. reflexivity.
  - rewrite IHt1 by lia. rewrite IHt2 by lia. reflexivity.
Qed.

(* The substitution lemma. *)
Lemma subst_subst : forall t u v j k,
  j <= k ->
  subst (subst t j u) k v = subst (subst t (S k) v) j (subst u (k - j) v).
Proof.
  induction t; intros u v j k Hk; cbn [lift subst].
  - destruct (Nat.ltb_spec n j).
    + vcrush.
    + destruct (Nat.eqb_spec n j).
      * subst n.
        replace k with ((k - j) + j) at 1 by lia.
        rewrite (subst_lift_comm u v j 0 (k - j)) by lia.
        vcrush.
      * destruct (Nat.ltb_spec n (S k)).
        -- vcrush.
        -- destruct (Nat.eqb_spec n (S k)).
           ++ subst n. vcrush.
              rewrite (subst_lift_cancel v _ k 0 j) by lia.
              reflexivity.
           ++ vcrush.
  - rewrite IHt by lia.
    replace (S k - S j) with (k - j) by lia.
    reflexivity.
  - rewrite IHt1 by lia. rewrite IHt2 by lia. reflexivity.
Qed.
