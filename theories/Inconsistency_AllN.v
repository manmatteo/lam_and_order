(* ========================================================================== *)
(* Sound, Axiom-Free Proof of Inconsistency of n-Permutability                *)
(* (Order-n Hagemann-Mitschke Chains) for ALL n >= 1 in Untyped Lambda-Beta   *)
(*                                                                            *)
(* Main theorems:                                                             *)
(*   1. hm_all_n_rfd : forall n >= 2, HM_n -> forall f, diag f = rfd f (diag f) *)
(*      Proves Piperno's Residual-Free Diagonal (id \in D) for EVERY order n  *)
(*      via an explicit inductive binary-tree doubling construction of        *)
(*      2^(n-1)-component hybrid Bekic mutual fixpoints.                      *)
(*                                                                            *)
(*   2. hm_all_n_inconsistent : forall n >= 1, HM_n -> forall x y : U, x = y  *)
(*      Every untyped lambda-beta theory (or model of S, K, Y, Y_ext)         *)
(*      admitting an order-n Hagemann-Mitschke chain ((n+1)-permutability)    *)
(*      for ANY n >= 1 is trivial.                                            *)
(*                                                                            *)
(* Verified with Rocq 9.1.1:                                                  *)
(*   Print Assumptions hm_all_n_inconsistent -> Closed under global context.  *)
(* ========================================================================== *)

From Stdlib Require Import Setoid PeanoNat Lia.

Section HM_AllN_Inconsistency.

  Context {U : Type}.
  Variable app : U -> U -> U.
  Variables S0 K Y : U.

  Local Infix "@" := app (at level 50, left associativity).

  Hypothesis K_law : forall x y, K @ x @ y = x.
  Hypothesis S_law : forall x y z, S0 @ x @ y @ z = (x @ z) @ (y @ z).
  Hypothesis Y_law : forall f, Y @ f = f @ (Y @ f).
  Hypothesis Y_ext : forall f g, (forall x, f @ x = g @ x) -> Y @ f = Y @ g.

  Definition I0 : U := S0 @ K @ K.

  Lemma I0_law : forall x, I0 @ x = x.
  Proof.
    intro x. unfold I0. rewrite S_law, K_law. reflexivity.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* Section 1: Internal S, K, I0 bracket-abstraction compiler                *)
  (* ------------------------------------------------------------------------ *)

  Inductive cexpr : Type :=
  | CVar   : nat -> cexpr
  | CConst : U -> cexpr
  | CApp   : cexpr -> cexpr -> cexpr.

  Fixpoint ceval (env : nat -> U) (e : cexpr) : U :=
    match e with
    | CVar n     => env n
    | CConst c   => c
    | CApp e1 e2 => ceval env e1 @ ceval env e2
    end.

  Fixpoint cabs (x : nat) (e : cexpr) : cexpr :=
    match e with
    | CVar y     => if Nat.eqb x y then CConst I0 else CApp (CConst K) (CVar y)
    | CConst c   => CApp (CConst K) (CConst c)
    | CApp e1 e2 => CApp (CApp (CConst S0) (cabs x e1)) (cabs x e2)
    end.

  Lemma cabs_correct : forall x e env v,
    ceval env (cabs x e) @ v = ceval (fun y => if Nat.eqb x y then v else env y) e.
  Proof.
    intros x e.
    induction e as [y | c | e1 IHe1 e2 IHe2]; intros env v; simpl.
    - destruct (Nat.eqb x y); [apply I0_law | apply K_law].
    - apply K_law.
    - rewrite S_law, IHe1, IHe2. reflexivity.
  Qed.

  Definition env0 : nat -> U := fun _ => I0.

  Definition compile1 (x1 : nat) (e : cexpr) : U :=
    ceval env0 (cabs x1 e).
  Definition compile2 (x1 x2 : nat) (e : cexpr) : U :=
    ceval env0 (cabs x1 (cabs x2 e)).
  Definition compile3 (x1 x2 x3 : nat) (e : cexpr) : U :=
    ceval env0 (cabs x1 (cabs x2 (cabs x3 e))).

  Definition cApp2 (f a b : cexpr) : cexpr := CApp (CApp f a) b.
  Definition cApp3 (f a b c : cexpr) : cexpr := CApp (CApp (CApp f a) b) c.

  (* Church pairs for binary-tree mutual fixpoints of arbitrary depth d *)
  Definition Pair : U := compile3 1 2 3 (cApp2 (CVar 3) (CVar 1) (CVar 2)).
  Definition Fst  : U := compile1 1 (CApp (CVar 1) (CConst K)).
  Definition Snd  : U := compile1 1 (CApp (CVar 1) (CApp (CConst K) (CConst I0))).

  Lemma Pair_law : forall x y f, Pair @ x @ y @ f = f @ x @ y.
  Proof.
    intros x y f. unfold Pair, compile3, cApp2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma Fst_Pair : forall x y, Fst @ (Pair @ x @ y) = x.
  Proof.
    intros x y. unfold Fst, compile1.
    rewrite cabs_correct. cbn [ceval Nat.eqb].
    rewrite Pair_law, K_law. reflexivity.
  Qed.

  Lemma Snd_Pair : forall x y, Snd @ (Pair @ x @ y) = y.
  Proof.
    intros x y. unfold Snd, compile1.
    rewrite cabs_correct. cbn [ceval Nat.eqb].
    rewrite Pair_law, K_law, I0_law. reflexivity.
  Qed.

  (* Nesting/unfolding lemma: \mu x. \mu y. f x y = f B B where B = \mu x. \mu y. f x y *)
  Lemma nesting_unfold : forall g : U,
    let B := Y @ compile1 1 (CApp (CConst Y) (CApp (CConst g) (CVar 1))) in
    B = Y @ (g @ B) /\ B = g @ B @ B.
  Proof.
    intro g.
    set (H := compile1 1 (CApp (CConst Y) (CApp (CConst g) (CVar 1)))).
    set (B := Y @ H).
    assert (HB1 : B = Y @ (g @ B)).
    {
      transitivity (H @ B); [apply Y_law |].
      unfold H, compile1. rewrite cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
    }
    split; [exact HB1 |].
    transitivity (Y @ (g @ B)); [exact HB1 |].
    rewrite Y_law at 1. f_equal. symmetry. exact HB1.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* Section 2: Binary trees of U-elements & tree mutual fixpoints            *)
  (* ------------------------------------------------------------------------ *)

  Fixpoint diag_tup (d : nat) (a : U) : U :=
    match d with
    | O    => a
    | S d' => Pair @ (diag_tup d' a) @ (diag_tup d' a)
    end.

  Fixpoint c_first_leaf (d : nat) : U :=
    match d with
    | O    => I0
    | S d' => compile1 1 (CApp (CConst (c_first_leaf d')) (CApp (CConst Fst) (CVar 1)))
    end.

  Fixpoint c_last_leaf (d : nat) : U :=
    match d with
    | O    => I0
    | S d' => compile1 1 (CApp (CConst (c_last_leaf d')) (CApp (CConst Snd) (CVar 1)))
    end.

  Fixpoint c_second_leaf (d : nat) : U :=
    match d with
    | O    => I0
    | S O  => Snd
    | S d' => compile1 1 (CApp (CConst (c_second_leaf d')) (CApp (CConst Fst) (CVar 1)))
    end.

  Lemma first_leaf_0 : forall x, c_first_leaf 0 @ x = x.
  Proof. intro x. apply I0_law. Qed.

  Lemma first_leaf_S : forall d pL pR,
    c_first_leaf (S d) @ (Pair @ pL @ pR) = c_first_leaf d @ pL.
  Proof.
    intros d pL pR. simpl. unfold compile1.
    rewrite cabs_correct. cbn [ceval Nat.eqb]. rewrite Fst_Pair. reflexivity.
  Qed.

  Lemma last_leaf_0 : forall x, c_last_leaf 0 @ x = x.
  Proof. intro x. apply I0_law. Qed.

  Lemma last_leaf_S : forall d pL pR,
    c_last_leaf (S d) @ (Pair @ pL @ pR) = c_last_leaf d @ pR.
  Proof.
    intros d pL pR. simpl. unfold compile1.
    rewrite cabs_correct. cbn [ceval Nat.eqb]. rewrite Snd_Pair. reflexivity.
  Qed.

  Lemma first_leaf_diag : forall d a, c_first_leaf d @ (diag_tup d a) = a.
  Proof.
    induction d as [| d' IH]; intro a.
    - apply first_leaf_0.
    - simpl diag_tup. rewrite first_leaf_S. apply IH.
  Qed.

  Lemma last_leaf_diag : forall d a, c_last_leaf d @ (diag_tup d a) = a.
  Proof.
    induction d as [| d' IH]; intro a.
    - apply last_leaf_0.
    - simpl diag_tup. rewrite last_leaf_S. apply IH.
  Qed.

  Lemma second_leaf_1 : forall x y, c_second_leaf 1 @ (Pair @ x @ y) = y.
  Proof. intros x y. simpl. apply Snd_Pair. Qed.

  Lemma second_leaf_SS : forall d pL pR,
    c_second_leaf (S (S d)) @ (Pair @ pL @ pR) = c_second_leaf (S d) @ pL.
  Proof.
    intros d pL pR. simpl. unfold compile1.
    rewrite cabs_correct. cbn [ceval Nat.eqb]. rewrite Fst_Pair. reflexivity.
  Qed.

  Lemma second_leaf_diag : forall d a, d >= 1 -> c_second_leaf d @ (diag_tup d a) = a.
  Proof.
    induction d as [| d' IH]; intros a Hd; [lia |].
    destruct d' as [| d''].
    - simpl diag_tup. apply second_leaf_1.
    - simpl diag_tup. rewrite second_leaf_SS. apply IH. lia.
  Qed.

  (* Pointwise map and zip on depth-d trees, compiled as U-combinators *)
  Fixpoint c_map_tree (d : nat) (g : U) : U :=
    match d with
    | O    => g
    | S d' => compile1 1 (cApp2 (CConst Pair)
                (CApp (CConst (c_map_tree d' g)) (CApp (CConst Fst) (CVar 1)))
                (CApp (CConst (c_map_tree d' g)) (CApp (CConst Snd) (CVar 1))))
    end.

  Lemma map_tree_0 : forall g x, c_map_tree 0 g @ x = g @ x.
  Proof. reflexivity. Qed.

  Lemma map_tree_S : forall d g pL pR,
    c_map_tree (S d) g @ (Pair @ pL @ pR) =
    Pair @ (c_map_tree d g @ pL) @ (c_map_tree d g @ pR).
  Proof.
    intros d g pL pR. simpl. unfold compile1, cApp2.
    rewrite cabs_correct. cbn [ceval Nat.eqb].
    rewrite Fst_Pair, Snd_Pair. reflexivity.
  Qed.

  Lemma map_tree_diag : forall d g a,
    c_map_tree d g @ (diag_tup d a) = diag_tup d (g @ a).
  Proof.
    induction d as [| d' IH]; intros g a.
    - reflexivity.
    - simpl diag_tup. rewrite map_tree_S, IH. reflexivity.
  Qed.

  (* Combinator producing diag_tup d x for any x : U *)
  Fixpoint c_diag_tup (d : nat) : U :=
    match d with
    | O    => I0
    | S d' => compile1 1 (cApp2 (CConst Pair)
                (CApp (CConst (c_diag_tup d')) (CVar 1))
                (CApp (CConst (c_diag_tup d')) (CVar 1)))
    end.

  Lemma c_diag_tup_spec : forall d x, c_diag_tup d @ x = diag_tup d x.
  Proof.
    induction d as [| d' IH]; intro x.
    - apply I0_law.
    - simpl. unfold compile1, cApp2.
      rewrite cabs_correct. cbn [ceval Nat.eqb]. rewrite IH. reflexivity.
  Qed.

  Fixpoint c_zip_tree (d : nat) (op : U) : U :=
    match d with
    | O    => op
    | S d' => compile2 1 2 (cApp2 (CConst Pair)
                (cApp2 (CConst (c_zip_tree d' op))
                   (CApp (CConst Fst) (CVar 1)) (CApp (CConst Fst) (CVar 2)))
                (cApp2 (CConst (c_zip_tree d' op))
                   (CApp (CConst Snd) (CVar 1)) (CApp (CConst Snd) (CVar 2))))
    end.

  Lemma zip_tree_0 : forall op x y, c_zip_tree 0 op @ x @ y = op @ x @ y.
  Proof. reflexivity. Qed.

  Lemma zip_tree_S : forall d op xL xR yL yR,
    c_zip_tree (S d) op @ (Pair @ xL @ xR) @ (Pair @ yL @ yR) =
    Pair @ (c_zip_tree d op @ xL @ yL) @ (c_zip_tree d op @ xR @ yR).
  Proof.
    intros d op xL xR yL yR. simpl. unfold compile2, cApp2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb].
    rewrite !Fst_Pair, !Snd_Pair. reflexivity.
  Qed.

  (* Depth-d tree with v1 at leaf 1 and vrest at all other leaves *)
  Fixpoint c_first_override (d : nat) : U :=
    match d with
    | O    => K
    | S d' => compile2 1 2 (cApp2 (CConst Pair)
                (cApp2 (CConst (c_first_override d')) (CVar 1) (CVar 2))
                (CApp (CConst (c_diag_tup d')) (CVar 2)))
    end.

  Lemma first_override_0 : forall v1 v2, c_first_override 0 @ v1 @ v2 = v1.
  Proof. intros v1 v2. apply K_law. Qed.

  Lemma first_override_S : forall d v1 v2,
    c_first_override (S d) @ v1 @ v2 =
    Pair @ (c_first_override d @ v1 @ v2) @ (diag_tup d v2).
  Proof.
    intros d v1 v2. simpl. unfold compile2, cApp2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb].
    rewrite c_diag_tup_spec. reflexivity.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* Section 3: Tree-shaped mutual fixpoints & collapse theorem               *)
  (* ------------------------------------------------------------------------ *)

  (* Predicate: p is a genuine depth-d binary tree of Pairs *)
  Fixpoint IsTree (d : nat) (p : U) : Prop :=
    match d with
    | O    => True
    | S d' => exists pL pR, p = Pair @ pL @ pR /\ IsTree d' pL /\ IsTree d' pR
    end.

  Lemma IsTree_diag : forall d a, IsTree d (diag_tup d a).
  Proof.
    induction d as [| d' IH]; intro a; simpl; [trivial |].
    exists (diag_tup d' a), (diag_tup d' a). auto.
  Qed.

  Lemma IsTree_map : forall d g p, IsTree d p -> IsTree d (c_map_tree d g @ p).
  Proof.
    induction d as [| d' IH]; intros g p Hp; [simpl; trivial |].
    destruct Hp as [pL [pR [-> [HL HR]]]].
    rewrite map_tree_S. simpl IsTree. exists (c_map_tree d' g @ pL), (c_map_tree d' g @ pR). auto.
  Qed.

  Lemma IsTree_first_override : forall d v1 v2, IsTree d (c_first_override d @ v1 @ v2).
  Proof.
    induction d as [| d' IH]; intros v1 v2; [simpl; trivial |].
    rewrite first_override_S. simpl IsTree.
    exists (c_first_override d' @ v1 @ v2), (diag_tup d' v2).
    split; [reflexivity | split; [apply IH | apply IsTree_diag]].
  Qed.

  Lemma IsTree_zip : forall d op t1 t2,
    IsTree d t1 -> IsTree d t2 -> IsTree d (c_zip_tree d op @ t1 @ t2).
  Proof.
    induction d as [| d' IH]; intros op t1 t2 H1 H2; [simpl; trivial |].
    destruct H1 as [aL [aR [-> [HaL HaR]]]].
    destruct H2 as [bL [bR [-> [HbL HbR]]]].
    rewrite zip_tree_S. simpl IsTree.
    exists (c_zip_tree d' op @ aL @ bL), (c_zip_tree d' op @ aR @ bR). auto.
  Qed.

  Lemma first_leaf_map : forall d g p,
    IsTree d p -> c_first_leaf d @ (c_map_tree d g @ p) = g @ (c_first_leaf d @ p).
  Proof.
    induction d as [| d' IH]; intros g p Hp.
    - rewrite !first_leaf_0, map_tree_0. reflexivity.
    - destruct Hp as [pL [pR [-> [HL HR]]]].
      rewrite map_tree_S, !first_leaf_S. apply IH; exact HL.
  Qed.

  Lemma last_leaf_map : forall d g p,
    IsTree d p -> c_last_leaf d @ (c_map_tree d g @ p) = g @ (c_last_leaf d @ p).
  Proof.
    induction d as [| d' IH]; intros g p Hp.
    - rewrite !last_leaf_0, map_tree_0. reflexivity.
    - destruct Hp as [pL [pR [-> [HL HR]]]].
      rewrite map_tree_S, !last_leaf_S. apply IH; exact HR.
  Qed.

  Lemma first_leaf_zip : forall d op t1 t2,
    IsTree d t1 -> IsTree d t2 ->
    c_first_leaf d @ (c_zip_tree d op @ t1 @ t2) =
    op @ (c_first_leaf d @ t1) @ (c_first_leaf d @ t2).
  Proof.
    induction d as [| d' IH]; intros op t1 t2 H1 H2.
    - rewrite !first_leaf_0, zip_tree_0. reflexivity.
    - destruct H1 as [aL [aR [-> [HaL HaR]]]].
      destruct H2 as [bL [bR [-> [HbL HbR]]]].
      rewrite zip_tree_S, !first_leaf_S. apply IH; assumption.
  Qed.

  Lemma last_leaf_zip : forall d op t1 t2,
    IsTree d t1 -> IsTree d t2 ->
    c_last_leaf d @ (c_zip_tree d op @ t1 @ t2) =
    op @ (c_last_leaf d @ t1) @ (c_last_leaf d @ t2).
  Proof.
    induction d as [| d' IH]; intros op t1 t2 H1 H2.
    - rewrite !last_leaf_0, zip_tree_0. reflexivity.
    - destruct H1 as [aL [aR [-> [HaL HaR]]]].
      destruct H2 as [bL [bR [-> [HbL HbR]]]].
      rewrite zip_tree_S, !last_leaf_S. apply IH; assumption.
  Qed.

  (* Depth-d tree fixpoint predicate: every leaf of A is Y (\w. leaf (B @ A @ w)) *)
  Fixpoint IsTreeFix (d : nat) (B : U) (A : U) : Prop :=
    match d with
    | O    => A = Y @ B
    | S d' =>
      exists AL AR,
        A = Pair @ AL @ AR /\
        IsTreeFix d' (compile1 0 (CApp (CConst Fst) (CApp (CConst B) (CVar 0)))) AL /\
        IsTreeFix d' (compile1 0 (CApp (CConst Snd) (CApp (CConst B) (CVar 0)))) AR
    end.

  Lemma IsTreeFix_IsTree : forall d B A, IsTreeFix d B A -> IsTree d A.
  Proof.
    induction d as [| d' IH]; intros B A HA; simpl in *; [trivial |].
    destruct HA as [AL [AR [-> [HL HR]]]].
    exists AL, AR. split; [reflexivity | split; eapply IH; eassumption].
  Qed.

  Lemma IsTreeFix_first_leaf : forall d B A,
    IsTreeFix d B A ->
    c_first_leaf d @ A = Y @ compile1 0 (CApp (CConst (c_first_leaf d)) (CApp (CConst B) (CVar 0))).
  Proof.
    induction d as [| d' IH]; intros B A HA.
    - simpl in HA. rewrite first_leaf_0, HA.
      apply Y_ext. intro w. unfold compile1. rewrite cabs_correct. cbn [ceval Nat.eqb].
      symmetry. apply first_leaf_0.
    - destruct HA as [AL [AR [-> [HL HR]]]].
      rewrite first_leaf_S. rewrite (IH _ _ HL).
      apply Y_ext. intro w. unfold compile1.
      rewrite !cabs_correct. cbn [ceval Nat.eqb].
      rewrite cabs_correct. cbn [ceval Nat.eqb].
      simpl c_first_leaf. unfold compile1. rewrite cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma IsTreeFix_last_leaf : forall d B A,
    IsTreeFix d B A ->
    c_last_leaf d @ A = Y @ compile1 0 (CApp (CConst (c_last_leaf d)) (CApp (CConst B) (CVar 0))).
  Proof.
    induction d as [| d' IH]; intros B A HA.
    - simpl in HA. rewrite last_leaf_0, HA.
      apply Y_ext. intro w. unfold compile1. rewrite cabs_correct. cbn [ceval Nat.eqb].
      symmetry. apply last_leaf_0.
    - destruct HA as [AL [AR [-> [HL HR]]]].
      rewrite last_leaf_S. rewrite (IH _ _ HR).
      apply Y_ext. intro w. unfold compile1.
      rewrite !cabs_correct. cbn [ceval Nat.eqb].
      rewrite cabs_correct. cbn [ceval Nat.eqb].
      simpl c_last_leaf. unfold compile1. rewrite cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  (* Constructive existence of a depth-d mutual fixpoint A for any combinator B_all : U
     where B_all @ p @ w produces a depth-d tree of U! *)
  Fixpoint mk_fix_expr (d : nat) (body_of_pw : cexpr) : cexpr :=
    match d with
    | O    => CApp (CConst Y) (cabs 0 body_of_pw)
    | S d' => cApp2 (CConst Pair)
                (mk_fix_expr d' (CApp (CConst Fst) body_of_pw))
                (mk_fix_expr d' (CApp (CConst Snd) body_of_pw))
    end.

  Lemma IsTreeFix_ext : forall d B1 B2 A,
    (forall w, B1 @ w = B2 @ w) -> IsTreeFix d B1 A -> IsTreeFix d B2 A.
  Proof.
    induction d as [| d' IH]; intros B1 B2 A Hext HA; simpl in *.
    - rewrite HA. apply Y_ext. exact Hext.
    - destruct HA as [AL [AR [-> [HL HR]]]].
      exists AL, AR. split; [reflexivity | split].
      + eapply IH; [| exact HL]. intro w. unfold compile1.
        rewrite !cabs_correct. cbn [ceval Nat.eqb]. rewrite Hext. reflexivity.
      + eapply IH; [| exact HR]. intro w. unfold compile1.
        rewrite !cabs_correct. cbn [ceval Nat.eqb]. rewrite Hext. reflexivity.
  Qed.

  Lemma mk_fix_expr_correct : forall d e env,
    IsTreeFix d (ceval env (cabs 0 e)) (ceval env (mk_fix_expr d e)).
  Proof.
    induction d as [| d' IH]; intros e env; simpl.
    - reflexivity.
    - unfold cApp2. cbn [ceval].
      eexists _, _. split; [reflexivity | split].
      + eapply IsTreeFix_ext; [| apply (IH (CApp (CConst Fst) e) env)].
        intro w. unfold compile1. rewrite !cabs_correct. cbn [ceval Nat.eqb].
        rewrite cabs_correct. reflexivity.
      + eapply IsTreeFix_ext; [| apply (IH (CApp (CConst Snd) e) env)].
        intro w. unfold compile1. rewrite !cabs_correct. cbn [ceval Nat.eqb].
        rewrite cabs_correct. reflexivity.
  Qed.

  Theorem tree_mutual_fixpoint : forall d (B_all : U),
    exists A : U, IsTreeFix d (B_all @ A) A.
  Proof.
    intros d B_all.
    set (e := CApp (CApp (CConst B_all) (CVar 1)) (CVar 0)).
    set (H := compile1 1 (mk_fix_expr d e)).
    set (A := Y @ H).
    exists A.
    assert (HA : A = ceval (fun y => if Nat.eqb 1 y then A else env0 y) (mk_fix_expr d e)).
    {
      transitivity (H @ A); [apply Y_law |].
      unfold H, compile1. apply cabs_correct.
    }
    rewrite HA at 2.
    eapply IsTreeFix_ext; [| apply mk_fix_expr_correct].
    intro w. rewrite cabs_correct. unfold e. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Fixpoint TreeValid (d : nat) (B : U -> U -> U) : Prop :=
    match d with
    | O => True
    | S O =>
      forall x1 x2,
        Fst @ (B (Pair @ x1 @ x2) x1) = Snd @ (B (Pair @ x1 @ x2) x2)
    | S (S d'' as d') =>
      (forall pR, IsTree d' pR -> TreeValid d' (fun pL w => Fst @ (B (Pair @ pL @ pR) w))) /\
      (forall pL, IsTree d' pL -> TreeValid d' (fun pR w => Snd @ (B (Pair @ pL @ pR) w))) /\
      (forall c d0 w,
        c_last_leaf d' @ (Fst @ (B (Pair @ (diag_tup d' c) @ (diag_tup d' d0)) w)) =
        c_first_leaf d' @ (Snd @ (B (Pair @ (diag_tup d' c) @ (diag_tup d' d0)) w)))
    end.

  Lemma TreeValid_ext : forall d (B1 B2 : U -> U -> U),
    (forall p w, IsTree d p -> B1 p w = B2 p w) ->
    TreeValid d B1 -> TreeValid d B2.
  Proof.
    induction d as [| d' IH]; intros B1 B2 Hext H1; [trivial |].
    destruct d' as [| d''].
    - intros x1 x2.
      assert (Hp : IsTree 1 (Pair @ x1 @ x2)) by (simpl; eexists _, _; auto).
      rewrite <- (Hext _ x1 Hp), <- (Hext _ x2 Hp). apply H1.
    - set (m := S d'') in *.
      destruct H1 as [HL [HR HE]]. repeat split.
      + intros pR HpR. eapply (IH (fun pL w => Fst @ B1 (Pair @ pL @ pR) w)); [| apply HL; exact HpR].
        intros pL w HpL. f_equal. apply Hext. simpl. exists pL, pR; auto.
      + intros pL HpL. eapply (IH (fun pR w => Snd @ B1 (Pair @ pL @ pR) w)); [| apply HR; exact HpL].
        intros pR w HpR. f_equal. apply Hext. simpl. exists pL, pR; auto.
      + intros c d0 w.
        assert (Hp : IsTree (S m) (Pair @ diag_tup m c @ diag_tup m d0)).
        { exists (diag_tup m c), (diag_tup m d0). split; [reflexivity | split; apply IsTree_diag]. }
        rewrite <- !(Hext _ w Hp). apply HE.
  Qed.

  Lemma tree_valid_collapse : forall d (B_all : U) (A : U),
    d >= 1 ->
    TreeValid d (fun p w => B_all @ p @ w) ->
    IsTreeFix d (B_all @ A) A ->
    exists a : U, A = diag_tup d a.
  Proof.
    induction d as [| d' IH]; intros B_all A Hd Hval Hfix; [lia |].
    destruct d' as [| d''].
    - destruct Hfix as [A1 [A2 [-> [H1 H2]]]].
      simpl in H1, H2.
      assert (EA1 : A1 = Fst @ (B_all @ (Pair @ A1 @ A2) @ A1)).
      {
        rewrite H1 at 1. rewrite Y_law at 1. rewrite <- H1.
        unfold compile1. rewrite cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
      }
      assert (EA2 : A2 = Snd @ (B_all @ (Pair @ A1 @ A2) @ A2)).
      {
        rewrite H2 at 1. rewrite Y_law at 1. rewrite <- H2.
        unfold compile1. rewrite cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
      }
      assert (H12 : A1 = A2).
      {
        transitivity (Fst @ (B_all @ (Pair @ A1 @ A2) @ A1)); [exact EA1 |].
        transitivity (Snd @ (B_all @ (Pair @ A1 @ A2) @ A2)); [apply Hval | symmetry; exact EA2].
      }
      exists A1. simpl diag_tup. rewrite H12. reflexivity.
    - set (m := S d'') in *.
      destruct Hval as [HvalL [HvalR HvalE]].
      destruct Hfix as [AL [AR [HA [HfixL HfixR]]]].
      assert (HtreeL : IsTree m AL) by (eapply IsTreeFix_IsTree; exact HfixL).
      assert (HtreeR : IsTree m AR) by (eapply IsTreeFix_IsTree; exact HfixR).
      set (B_L := compile2 1 0 (CApp (CConst Fst)
                    (CApp (CApp (CConst B_all) (cApp2 (CConst Pair) (CVar 1) (CConst AR))) (CVar 0)))).
      assert (HBL_app : forall pL w, B_L @ pL @ w = Fst @ (B_all @ (Pair @ pL @ AR) @ w)).
      { intros pL w. unfold B_L, compile2, cApp2. rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity. }
      assert (HfixL' : IsTreeFix m (B_L @ AL) AL).
      {
        eapply IsTreeFix_ext; [| exact HfixL].
        intro w. unfold compile1. rewrite cabs_correct. cbn [ceval Nat.eqb].
        rewrite HA, HBL_app. reflexivity.
      }
      assert (HvalL' : TreeValid m (fun pL w => B_L @ pL @ w)).
      {
        eapply TreeValid_ext; [| apply HvalL; exact HtreeR].
        intros pL w _. symmetry. apply HBL_app.
      }
      destruct (IH B_L AL (ltac:(lia)) HvalL' HfixL') as [aL HaL].
      set (B_R := compile2 1 0 (CApp (CConst Snd)
                    (CApp (CApp (CConst B_all) (cApp2 (CConst Pair) (CConst AL) (CVar 1))) (CVar 0)))).
      assert (HBR_app : forall pR w, B_R @ pR @ w = Snd @ (B_all @ (Pair @ AL @ pR) @ w)).
      { intros pR w. unfold B_R, compile2, cApp2. rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity. }
      assert (HfixR' : IsTreeFix m (B_R @ AR) AR).
      {
        eapply IsTreeFix_ext; [| exact HfixR].
        intro w. unfold compile1. rewrite cabs_correct. cbn [ceval Nat.eqb].
        rewrite HA, HBR_app. reflexivity.
      }
      assert (HvalR' : TreeValid m (fun pR w => B_R @ pR @ w)).
      {
        eapply TreeValid_ext; [| apply HvalR; exact HtreeL].
        intros pR w _. symmetry. apply HBR_app.
      }
      destruct (IH B_R AR (ltac:(lia)) HvalR' HfixR') as [aR HaR].
      (* Now AL = diag_tup m aL and AR = diag_tup m aR; merge aL = aR via E-link + Y_ext! *)
      assert (HaLR : aL = aR).
      {
        rewrite <- (last_leaf_diag m aL), <- HaL.
        rewrite <- (first_leaf_diag m aR), <- HaR.
        rewrite (IsTreeFix_last_leaf m _ _ HfixL').
        rewrite (IsTreeFix_first_leaf m _ _ HfixR').
        apply Y_ext. intro w.
        unfold compile1. rewrite !cabs_correct. cbn [ceval Nat.eqb].
        rewrite HBL_app, HBR_app, HaL, HaR.
        apply HvalE.
      }
      exists aL. simpl diag_tup. rewrite HA, HaL, HaR, HaLR. reflexivity.
  Qed.

  (* Pointwise zip of two TreeValid systems preserves TreeValid! *)
  Lemma TreeValid_zip : forall d op (B1 B2 : U -> U -> U),
    (forall p w, IsTree d p -> IsTree d (B1 p w)) ->
    (forall p w, IsTree d p -> IsTree d (B2 p w)) ->
    TreeValid d B1 -> TreeValid d B2 ->
    TreeValid d (fun p w => c_zip_tree d op @ (B1 p w) @ (B2 p w)).
  Proof.
    induction d as [| d' IH]; intros op B1 B2 HT1 HT2 HV1 HV2; [trivial |].
    destruct d' as [| d''].
    - intros x1 x2.
      assert (Hp : IsTree 1 (Pair @ x1 @ x2)) by (simpl; eexists _, _; auto).
      destruct (HT1 _ x1 Hp) as [a1 [a2 [Ea12 _]]].
      destruct (HT1 _ x2 Hp) as [b1 [b2 [Eb12 _]]].
      destruct (HT2 _ x1 Hp) as [c1 [c2 [Ec12 _]]].
      destruct (HT2 _ x2 Hp) as [d1 [d2 [Ed12 _]]].
      rewrite Ea12, Eb12, Ec12, Ed12, !zip_tree_S, !Fst_Pair, !Snd_Pair, !zip_tree_0.
      specialize (HV1 x1 x2). rewrite Ea12, Eb12, Fst_Pair, Snd_Pair in HV1.
      specialize (HV2 x1 x2). rewrite Ec12, Ed12, Fst_Pair, Snd_Pair in HV2.
      rewrite HV1, HV2. reflexivity.
    - set (m := S d'') in *.
      destruct HV1 as [HV1L [HV1R HV1E]].
      destruct HV2 as [HV2L [HV2R HV2E]].
      repeat split.
      + intros pR HpR.
        eapply TreeValid_ext with (B1 := fun pL w =>
          c_zip_tree m op @ (Fst @ B1 (Pair @ pL @ pR) w) @ (Fst @ B2 (Pair @ pL @ pR) w)).
        * intros pL w HpL.
          assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
          destruct (HT1 _ w Hp) as [xL [xR [Ex _]]].
          destruct (HT2 _ w Hp) as [yL [yR [Ey _]]].
          rewrite Ex, Ey, zip_tree_S, !Fst_Pair. reflexivity.
        * apply IH.
          -- intros pL w HpL.
             assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
             destruct (HT1 _ w Hp) as [xL [xR [-> [HxL _]]]]. rewrite Fst_Pair. exact HxL.
          -- intros pL w HpL.
             assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
             destruct (HT2 _ w Hp) as [yL [yR [-> [HyL _]]]]. rewrite Fst_Pair. exact HyL.
          -- apply HV1L; exact HpR.
          -- apply HV2L; exact HpR.
      + intros pL HpL.
        eapply TreeValid_ext with (B1 := fun pR w =>
          c_zip_tree m op @ (Snd @ B1 (Pair @ pL @ pR) w) @ (Snd @ B2 (Pair @ pL @ pR) w)).
        * intros pR w HpR.
          assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
          destruct (HT1 _ w Hp) as [xL [xR [Ex _]]].
          destruct (HT2 _ w Hp) as [yL [yR [Ey _]]].
          rewrite Ex, Ey, zip_tree_S, !Snd_Pair. reflexivity.
        * apply IH.
          -- intros pR w HpR.
             assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
             destruct (HT1 _ w Hp) as [xL [xR [-> [_ HxR]]]]. rewrite Snd_Pair. exact HxR.
          -- intros pR w HpR.
             assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
             destruct (HT2 _ w Hp) as [yL [yR [-> [_ HyR]]]]. rewrite Snd_Pair. exact HyR.
          -- apply HV1R; exact HpL.
          -- apply HV2R; exact HpL.
      + intros c d0 w.
        assert (Hp : IsTree (S m) (Pair @ diag_tup m c @ diag_tup m d0)).
        { exists (diag_tup m c), (diag_tup m d0). split; [reflexivity | split; apply IsTree_diag]. }
        destruct (HT1 _ w Hp) as [xL [xR [Ex [HxL HxR]]]].
        destruct (HT2 _ w Hp) as [yL [yR [Ey [HyL HyR]]]].
        rewrite Ex, Ey, zip_tree_S, Fst_Pair, Snd_Pair.
        rewrite last_leaf_zip, first_leaf_zip by assumption.
        specialize (HV1E c d0 w). rewrite Ex, Fst_Pair, Snd_Pair in HV1E.
        specialize (HV2E c d0 w). rewrite Ey, Fst_Pair, Snd_Pair in HV2E.
        rewrite HV1E, HV2E. reflexivity.
  Qed.

  (* Constant-in-w diag tree (even depending on p) is always TreeValid *)
  Lemma TreeValid_const_diag_fn : forall d (fn : U -> U),
    TreeValid d (fun p _ => diag_tup d (fn p)).
  Proof.
    induction d as [| d' IH]; intro fn; [simpl; trivial |].
    destruct d' as [| d''].
    - intros x1 x2. simpl diag_tup. rewrite Fst_Pair, Snd_Pair. reflexivity.
    - set (m := S d'') in *. repeat split.
      + intros pR _. eapply TreeValid_ext; [| apply (IH (fun pL => fn (Pair @ pL @ pR)))].
        intros pL w _.
        change (diag_tup (S m) (fn (Pair @ pL @ pR)))
          with (Pair @ diag_tup m (fn (Pair @ pL @ pR)) @ diag_tup m (fn (Pair @ pL @ pR))).
        rewrite Fst_Pair. reflexivity.
      + intros pL _. eapply TreeValid_ext; [| apply (IH (fun pR => fn (Pair @ pL @ pR)))].
        intros pR w _.
        change (diag_tup (S m) (fn (Pair @ pL @ pR)))
          with (Pair @ diag_tup m (fn (Pair @ pL @ pR)) @ diag_tup m (fn (Pair @ pL @ pR))).
        rewrite Snd_Pair. reflexivity.
      + intros c d0 w.
        change (diag_tup (S m) (fn (Pair @ diag_tup m c @ diag_tup m d0)))
          with (Pair @ diag_tup m (fn (Pair @ diag_tup m c @ diag_tup m d0))
                     @ diag_tup m (fn (Pair @ diag_tup m c @ diag_tup m d0))).
        rewrite Fst_Pair, Snd_Pair, last_leaf_diag, first_leaf_diag. reflexivity.
  Qed.

  Lemma TreeValid_const_diag : forall d v,
    TreeValid d (fun _ _ => diag_tup d v).
  Proof.
    intros d v. apply (TreeValid_const_diag_fn d (fun _ => v)).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* Section 4: Inductive Doubling Construction for Arbitrary Order n         *)
  (* ------------------------------------------------------------------------ *)

  (* Interior HM chain axioms for M 1 .. M (d + 1) (NO head or last axiom!) *)
  Definition HM_interior (d : nat) (M : nat -> U) : Prop :=
    (forall i, 1 <= i <= d -> forall x y, M i @ x @ x @ y = M (S i) @ x @ y @ y) /\
    (forall i, 1 <= i <= S d -> forall x, M i @ x @ x @ x = x).

  Lemma HM_interior_shift : forall d M,
    HM_interior (S d) M -> HM_interior d (fun i => M (S i)).
  Proof.
    intros d M [Hst Hid]. split.
    - intros i Hi x y. apply Hst. lia.
    - intros i Hi x. apply Hid. lia.
  Qed.

  Lemma HM_interior_trunc : forall d M,
    HM_interior (S d) M -> HM_interior d M.
  Proof.
    intros d M [Hst Hid]. split.
    - intros i Hi x y. apply Hst. lia.
    - intros i Hi x. apply Hid. lia.
  Qed.

  (* Combinator for left-iterated M_op(_, d0, d0):
       c_iterL op 0 = K  (i.e. \x d0. x)
       c_iterL op (S r) = \x d0. op @ (c_iterL op r @ x @ d0) @ d0 @ d0 *)
  Fixpoint c_iterL (op : U) (r : nat) : U :=
    match r with
    | O    => K
    | S r' => compile2 1 2 (cApp3 (CConst op)
                (cApp2 (CConst (c_iterL op r')) (CVar 1) (CVar 2))
                (CVar 2) (CVar 2))
    end.

  Lemma iterL_0 : forall op x d0, c_iterL op 0 @ x @ d0 = x.
  Proof. intros op x d0. apply K_law. Qed.

  Lemma iterL_S : forall op r x d0,
    c_iterL op (S r) @ x @ d0 = op @ (c_iterL op r @ x @ d0) @ d0 @ d0.
  Proof.
    intros op r x d0. simpl. unfold compile2, cApp3, cApp2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma iterL_add : forall op r1 r2 x d0,
    c_iterL op r1 @ (c_iterL op r2 @ x @ d0) @ d0 = c_iterL op (r1 + r2) @ x @ d0.
  Proof.
    induction r1 as [| r1' IH]; intros r2 x d0.
    - rewrite iterL_0. reflexivity.
    - simpl plus. rewrite !iterL_S, IH. reflexivity.
  Qed.

  Lemma iterL_idem : forall op r a,
    (forall x, op @ x @ x @ x = x) -> c_iterL op r @ a @ a = a.
  Proof.
    induction r as [| r' IH]; intros a Hid.
    - apply iterL_0.
    - rewrite iterL_S, IH; [apply Hid | exact Hid].
  Qed.

  (* Combinator for right-iterated op(c, _, _):
       c_iterR op 0 = \c x. x
       c_iterR op (S r) = \c x. op @ c @ (c_iterR op r @ c @ x) @ (c_iterR op r @ c @ x) *)
  Fixpoint c_iterR (op : U) (r : nat) : U :=
    match r with
    | O    => compile2 1 2 (CVar 2)
    | S r' => compile2 1 2 (cApp3 (CConst op) (CVar 1)
                (cApp2 (CConst (c_iterR op r')) (CVar 1) (CVar 2))
                (cApp2 (CConst (c_iterR op r')) (CVar 1) (CVar 2)))
    end.

  Lemma iterR_0 : forall op c x, c_iterR op 0 @ c @ x = x.
  Proof.
    intros op c x. unfold c_iterR, compile2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma iterR_S : forall op r c x,
    c_iterR op (S r) @ c @ x =
    op @ c @ (c_iterR op r @ c @ x) @ (c_iterR op r @ c @ x).
  Proof.
    intros op r c x. simpl. unfold compile2, cApp3, cApp2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma iterR_idem : forall op r a,
    (forall x, op @ x @ x @ x = x) -> c_iterR op r @ a @ a = a.
  Proof.
    induction r as [| r' IH]; intros a Hid.
    - apply iterR_0.
    - rewrite iterR_S, IH; [apply Hid | exact Hid].
  Qed.

  (* Also right-iterated op(c, c, _): equals c_iterR (next op) by Hstep! *)
  Fixpoint c_iterR2 (op : U) (r : nat) : U :=
    match r with
    | O    => compile2 1 2 (CVar 2)
    | S r' => compile2 1 2 (cApp3 (CConst op) (CVar 1) (CVar 1)
                (cApp2 (CConst (c_iterR2 op r')) (CVar 1) (CVar 2)))
    end.

  Lemma iterR2_0 : forall op c x, c_iterR2 op 0 @ c @ x = x.
  Proof.
    intros op c x. unfold c_iterR2, compile2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma iterR2_S : forall op r c x,
    c_iterR2 op (S r) @ c @ x = op @ c @ c @ (c_iterR2 op r @ c @ x).
  Proof.
    intros op r c x. simpl. unfold compile2, cApp3, cApp2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma iterR2_add : forall op r1 r2 c x,
    c_iterR2 op r1 @ c @ (c_iterR2 op r2 @ c @ x) = c_iterR2 op (r1 + r2) @ c @ x.
  Proof.
    induction r1 as [| r1' IH]; intros r2 c x.
    - rewrite iterR2_0. reflexivity.
    - simpl plus. rewrite !iterR2_S, IH. reflexivity.
  Qed.

  Lemma iterR2_eq_iterR : forall op1 op2 r c x,
    (forall u v, op1 @ u @ u @ v = op2 @ u @ v @ v) ->
    c_iterR2 op1 r @ c @ x = c_iterR op2 r @ c @ x.
  Proof.
    induction r as [| r' IH]; intros c x Hst.
    - rewrite iterR2_0, iterR_0. reflexivity.
    - rewrite iterR2_S, iterR_S, IH; [apply Hst | exact Hst].
  Qed.

  (* Head-bridge combinator H_m(M1, M2, m) @ w @ a1 @ d0:
       H_0 w a1 d0 = w
       H_{r+1} w a1 d0 = M1 @ (H_r w a1 d0) @ (c_iterL M2 r @ a1 @ d0) @ d0 *)
  Fixpoint c_H (M1 M2 : U) (r : nat) : U :=
    match r with
    | O    => compile3 1 2 3 (CVar 1)
    | S r' => compile3 1 2 3 (cApp3 (CConst M1)
                (cApp3 (CConst (c_H M1 M2 r')) (CVar 1) (CVar 2) (CVar 3))
                (cApp2 (CConst (c_iterL M2 r')) (CVar 2) (CVar 3))
                (CVar 3))
    end.

  Lemma c_H_0 : forall M1 M2 w a1 d0, c_H M1 M2 0 @ w @ a1 @ d0 = w.
  Proof.
    intros M1 M2 w a1 d0. unfold c_H, compile3.
    rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma c_H_S : forall M1 M2 r w a1 d0,
    c_H M1 M2 (S r) @ w @ a1 @ d0 =
    M1 @ (c_H M1 M2 r @ w @ a1 @ d0) @ (c_iterL M2 r @ a1 @ d0) @ d0.
  Proof.
    intros M1 M2 r w a1 d0. simpl. unfold compile3, cApp3, cApp2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma c_H_unfold : forall M1 M2 r a1 d0,
    (forall x y, M1 @ x @ x @ y = M2 @ x @ y @ y) ->
    c_H M1 M2 r @ a1 @ a1 @ d0 = c_iterL M2 r @ a1 @ d0.
  Proof.
    induction r as [| r' IH]; intros a1 d0 Hst.
    - rewrite c_H_0, iterL_0. reflexivity.
    - rewrite c_H_S, iterL_S, IH; [apply Hst | exact Hst].
  Qed.

  Lemma c_H_diag : forall M1 M2 r w a,
    (forall x, M2 @ x @ x @ x = x) ->
    c_H M1 M2 r @ w @ a @ a = c_iterL M1 r @ w @ a.
  Proof.
    induction r as [| r' IH]; intros w a Hid2.
    - rewrite c_H_0, iterL_0. reflexivity.
    - rewrite c_H_S, iterL_S, IH, iterL_idem; [reflexivity | exact Hid2 | exact Hid2].
  Qed.

  (* Cleanest 3-way zip_tree: combines three depth-d trees with a static ternary U op! *)
  Fixpoint c_zip3_tree (d : nat) (op : U) : U :=
    match d with
    | O    => op
    | S d' => compile3 1 2 3 (cApp2 (CConst Pair)
                (cApp3 (CConst (c_zip3_tree d' op))
                   (CApp (CConst Fst) (CVar 1)) (CApp (CConst Fst) (CVar 2)) (CApp (CConst Fst) (CVar 3)))
                (cApp3 (CConst (c_zip3_tree d' op))
                   (CApp (CConst Snd) (CVar 1)) (CApp (CConst Snd) (CVar 2)) (CApp (CConst Snd) (CVar 3))))
    end.

  Lemma zip3_tree_0 : forall op x y z, c_zip3_tree 0 op @ x @ y @ z = op @ x @ y @ z.
  Proof. reflexivity. Qed.

  Lemma zip3_tree_S : forall d op xL xR yL yR zL zR,
    c_zip3_tree (S d) op @ (Pair @ xL @ xR) @ (Pair @ yL @ yR) @ (Pair @ zL @ zR) =
    Pair @ (c_zip3_tree d op @ xL @ yL @ zL) @ (c_zip3_tree d op @ xR @ yR @ zR).
  Proof.
    intros d op xL xR yL yR zL zR. simpl. unfold compile3, cApp2, cApp3.
    rewrite !cabs_correct. cbn [ceval Nat.eqb].
    rewrite !Fst_Pair, !Snd_Pair. reflexivity.
  Qed.

  Lemma IsTree_zip3 : forall d op t1 t2 t3,
    IsTree d t1 -> IsTree d t2 -> IsTree d t3 -> IsTree d (c_zip3_tree d op @ t1 @ t2 @ t3).
  Proof.
    induction d as [| d' IH]; intros op t1 t2 t3 H1 H2 H3; [simpl; trivial |].
    destruct H1 as [aL [aR [-> [HaL HaR]]]].
    destruct H2 as [bL [bR [-> [HbL HbR]]]].
    destruct H3 as [cL [cR [-> [HcL HcR]]]].
    rewrite zip3_tree_S. simpl IsTree.
    exists (c_zip3_tree d' op @ aL @ bL @ cL), (c_zip3_tree d' op @ aR @ bR @ cR). auto.
  Qed.

  Lemma first_leaf_zip3 : forall d op t1 t2 t3,
    IsTree d t1 -> IsTree d t2 -> IsTree d t3 ->
    c_first_leaf d @ (c_zip3_tree d op @ t1 @ t2 @ t3) =
    op @ (c_first_leaf d @ t1) @ (c_first_leaf d @ t2) @ (c_first_leaf d @ t3).
  Proof.
    induction d as [| d' IH]; intros op t1 t2 t3 H1 H2 H3.
    - rewrite !first_leaf_0, zip3_tree_0. reflexivity.
    - destruct H1 as [aL [aR [-> [HaL HaR]]]].
      destruct H2 as [bL [bR [-> [HbL HbR]]]].
      destruct H3 as [cL [cR [-> [HcL HcR]]]].
      rewrite zip3_tree_S, !first_leaf_S. apply IH; assumption.
  Qed.

  Lemma last_leaf_zip3 : forall d op t1 t2 t3,
    IsTree d t1 -> IsTree d t2 -> IsTree d t3 ->
    c_last_leaf d @ (c_zip3_tree d op @ t1 @ t2 @ t3) =
    op @ (c_last_leaf d @ t1) @ (c_last_leaf d @ t2) @ (c_last_leaf d @ t3).
  Proof.
    induction d as [| d' IH]; intros op t1 t2 t3 H1 H2 H3.
    - rewrite !last_leaf_0, zip3_tree_0. reflexivity.
    - destruct H1 as [aL [aR [-> [HaL HaR]]]].
      destruct H2 as [bL [bR [-> [HbL HbR]]]].
      destruct H3 as [cL [cR [-> [HcL HcR]]]].
      rewrite zip3_tree_S, !last_leaf_S. apply IH; assumption.
  Qed.

  Lemma TreeValid_zip3 : forall d op (B1 B2 B3 : U -> U -> U),
    (forall p w, IsTree d p -> IsTree d (B1 p w)) ->
    (forall p w, IsTree d p -> IsTree d (B2 p w)) ->
    (forall p w, IsTree d p -> IsTree d (B3 p w)) ->
    TreeValid d B1 -> TreeValid d B2 -> TreeValid d B3 ->
    TreeValid d (fun p w => c_zip3_tree d op @ (B1 p w) @ (B2 p w) @ (B3 p w)).
  Proof.
    induction d as [| d' IH]; intros op B1 B2 B3 HT1 HT2 HT3 HV1 HV2 HV3; [trivial |].
    destruct d' as [| d''].
    - intros x1 x2.
      assert (Hp : IsTree 1 (Pair @ x1 @ x2)) by (simpl; eexists _, _; auto).
      destruct (HT1 _ x1 Hp) as [a1 [a2 [Ea12 _]]].
      destruct (HT1 _ x2 Hp) as [b1 [b2 [Eb12 _]]].
      destruct (HT2 _ x1 Hp) as [c1 [c2 [Ec12 _]]].
      destruct (HT2 _ x2 Hp) as [d1 [d2 [Ed12 _]]].
      destruct (HT3 _ x1 Hp) as [e1 [e2 [Ee12 _]]].
      destruct (HT3 _ x2 Hp) as [f1 [f2 [Ef12 _]]].
      rewrite Ea12, Eb12, Ec12, Ed12, Ee12, Ef12, !zip3_tree_S, !Fst_Pair, !Snd_Pair, !zip3_tree_0.
      specialize (HV1 x1 x2). rewrite Ea12, Eb12, Fst_Pair, Snd_Pair in HV1.
      specialize (HV2 x1 x2). rewrite Ec12, Ed12, Fst_Pair, Snd_Pair in HV2.
      specialize (HV3 x1 x2). rewrite Ee12, Ef12, Fst_Pair, Snd_Pair in HV3.
      rewrite HV1, HV2, HV3. reflexivity.
    - set (m := S d'') in *.
      destruct HV1 as [HV1L [HV1R HV1E]].
      destruct HV2 as [HV2L [HV2R HV2E]].
      destruct HV3 as [HV3L [HV3R HV3E]].
      repeat split.
      + intros pR HpR.
        eapply TreeValid_ext with (B1 := fun pL w =>
          c_zip3_tree m op @ (Fst @ B1 (Pair @ pL @ pR) w)
                           @ (Fst @ B2 (Pair @ pL @ pR) w)
                           @ (Fst @ B3 (Pair @ pL @ pR) w)).
        * intros pL w HpL.
          assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
          destruct (HT1 _ w Hp) as [xL [xR [Ex _]]].
          destruct (HT2 _ w Hp) as [yL [yR [Ey _]]].
          destruct (HT3 _ w Hp) as [zL [zR [Ez _]]].
          rewrite Ex, Ey, Ez, zip3_tree_S, !Fst_Pair. reflexivity.
        * apply IH.
          -- intros pL w HpL.
             assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
             destruct (HT1 _ w Hp) as [xL [xR [-> [HxL _]]]]. rewrite Fst_Pair. exact HxL.
          -- intros pL w HpL.
             assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
             destruct (HT2 _ w Hp) as [yL [yR [-> [HyL _]]]]. rewrite Fst_Pair. exact HyL.
          -- intros pL w HpL.
             assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
             destruct (HT3 _ w Hp) as [zL [zR [-> [HzL _]]]]. rewrite Fst_Pair. exact HzL.
          -- apply HV1L; exact HpR.
          -- apply HV2L; exact HpR.
          -- apply HV3L; exact HpR.
      + intros pL HpL.
        eapply TreeValid_ext with (B1 := fun pR w =>
          c_zip3_tree m op @ (Snd @ B1 (Pair @ pL @ pR) w)
                           @ (Snd @ B2 (Pair @ pL @ pR) w)
                           @ (Snd @ B3 (Pair @ pL @ pR) w)).
        * intros pR w HpR.
          assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
          destruct (HT1 _ w Hp) as [xL [xR [Ex _]]].
          destruct (HT2 _ w Hp) as [yL [yR [Ey _]]].
          destruct (HT3 _ w Hp) as [zL [zR [Ez _]]].
          rewrite Ex, Ey, Ez, zip3_tree_S, !Snd_Pair. reflexivity.
        * apply IH.
          -- intros pR w HpR.
             assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
             destruct (HT1 _ w Hp) as [xL [xR [-> [_ HxR]]]]. rewrite Snd_Pair. exact HxR.
          -- intros pR w HpR.
             assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
             destruct (HT2 _ w Hp) as [yL [yR [-> [_ HyR]]]]. rewrite Snd_Pair. exact HyR.
          -- intros pR w HpR.
             assert (Hp : IsTree (S m) (Pair @ pL @ pR)) by (simpl; exists pL, pR; auto).
             destruct (HT3 _ w Hp) as [zL [zR [-> [_ HzR]]]]. rewrite Snd_Pair. exact HzR.
          -- apply HV1R; exact HpL.
          -- apply HV2R; exact HpL.
          -- apply HV3R; exact HpL.
      + intros c d0 w.
        assert (Hp : IsTree (S m) (Pair @ diag_tup m c @ diag_tup m d0)).
        { exists (diag_tup m c), (diag_tup m d0). split; [reflexivity | split; apply IsTree_diag]. }
        destruct (HT1 _ w Hp) as [xL [xR [Ex [HxL HxR]]]].
        destruct (HT2 _ w Hp) as [yL [yR [Ey [HyL HyR]]]].
        destruct (HT3 _ w Hp) as [zL [zR [Ez [HzL HzR]]]].
        rewrite Ex, Ey, Ez, zip3_tree_S, Fst_Pair, Snd_Pair.
        rewrite last_leaf_zip3, first_leaf_zip3 by assumption.
        specialize (HV1E c d0 w). rewrite Ex, Fst_Pair, Snd_Pair in HV1E.
        specialize (HV2E c d0 w). rewrite Ey, Fst_Pair, Snd_Pair in HV2E.
        specialize (HV3E c d0 w). rewrite Ez, Fst_Pair, Snd_Pair in HV3E.
        rewrite HV1E, HV2E, HV3E. reflexivity.
  Qed.

  (* Clean right-half layer wrapper using c_zip3_tree!
     Takes (tc_tree, Y_tree, S_tree) -> T_r *)
  Fixpoint c_wrap (d : nat) (Mlast : U) (r : nat) : U :=
    match r with
    | O    => compile3 1 2 3 (CVar 3)
    | S r' =>
      let op_r := compile3 4 5 6 (cApp3 (CConst Mlast) (CVar 4)
                    (cApp2 (CConst (c_iterR Mlast r')) (CVar 4) (CVar 5))
                    (CVar 6)) in
      compile3 1 2 3 (cApp3 (CConst (c_zip3_tree d op_r))
        (CVar 1) (CVar 2)
        (cApp3 (CConst (c_wrap d Mlast r')) (CVar 1) (CVar 2) (CVar 3)))
    end.

  Lemma c_wrap_0 : forall d Mlast tc Yt St,
    c_wrap d Mlast 0 @ tc @ Yt @ St = St.
  Proof.
    intros d Mlast tc Yt St. unfold c_wrap, compile3.
    rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma c_wrap_S : forall d Mlast r tc Yt St,
    c_wrap d Mlast (S r) @ tc @ Yt @ St =
    c_zip3_tree d
      (compile3 4 5 6 (cApp3 (CConst Mlast) (CVar 4)
         (cApp2 (CConst (c_iterR Mlast r)) (CVar 4) (CVar 5))
         (CVar 6)))
      @ tc @ Yt @ (c_wrap d Mlast r @ tc @ Yt @ St).
  Proof.
    intros d Mlast r tc Yt St. simpl. unfold compile3, cApp3, cApp2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma IsTree_wrap : forall d Mlast r tc Yt St,
    IsTree d tc -> IsTree d Yt -> IsTree d St ->
    IsTree d (c_wrap d Mlast r @ tc @ Yt @ St).
  Proof.
    induction r as [| r' IH]; intros tc Yt St Htc HY HS.
    - rewrite c_wrap_0. exact HS.
    - rewrite c_wrap_S. apply IsTree_zip3; [exact Htc | exact HY | apply IH; assumption].
  Qed.

  Lemma TreeValid_wrap : forall d Mlast r (TC YB SB : U -> U -> U),
    (forall p w, IsTree d p -> IsTree d (TC p w)) ->
    (forall p w, IsTree d p -> IsTree d (YB p w)) ->
    (forall p w, IsTree d p -> IsTree d (SB p w)) ->
    TreeValid d TC -> TreeValid d YB -> TreeValid d SB ->
    TreeValid d (fun p w => c_wrap d Mlast r @ (TC p w) @ (YB p w) @ (SB p w)).
  Proof.
    induction r as [| r' IH]; intros TC YB SB HTC HYB HSB VTC VYB VSB.
    - eapply TreeValid_ext; [| exact VSB].
      intros p w _. symmetry. apply c_wrap_0.
    - eapply TreeValid_ext with (B1 := fun p w =>
        c_zip3_tree d _ @ (TC p w) @ (YB p w) @ (c_wrap d Mlast r' @ (TC p w) @ (YB p w) @ (SB p w))).
      + intros p w _. symmetry. apply c_wrap_S.
      + apply TreeValid_zip3; try assumption.
        * intros p w Hp. apply IsTree_wrap; auto.
        * apply IH; assumption.
  Qed.

  Lemma first_leaf_wrap : forall d Mlast r c0 y0 tc Yt St,
    IsTree d tc -> IsTree d Yt -> IsTree d St ->
    c_first_leaf d @ tc = c0 ->
    c_first_leaf d @ Yt = y0 ->
    c_first_leaf d @ St = y0 ->
    c_first_leaf d @ (c_wrap d Mlast r @ tc @ Yt @ St) = c_iterR Mlast r @ c0 @ y0.
  Proof.
    induction r as [| r' IH]; intros c0 y0 tc Yt St Htc HY HS Hc Hy Hs.
    - rewrite c_wrap_0, iterR_0. exact Hs.
    - rewrite c_wrap_S, first_leaf_zip3; [| exact Htc | exact HY | apply IsTree_wrap; assumption].
      unfold compile3, cApp3, cApp2. rewrite !cabs_correct. cbn [ceval Nat.eqb].
      rewrite Hc, Hy, (IH c0 y0 tc Yt St Htc HY HS Hc Hy Hs), iterR_S. reflexivity.
  Qed.

  Lemma last_leaf_wrap : forall d Mlast r a0 tc Yt St,
    (forall x, Mlast @ x @ x @ x = x) ->
    IsTree d tc -> IsTree d Yt -> IsTree d St ->
    c_last_leaf d @ tc = a0 ->
    c_last_leaf d @ Yt = a0 ->
    c_last_leaf d @ (c_wrap d Mlast r @ tc @ Yt @ St) =
    c_iterR2 Mlast r @ a0 @ (c_last_leaf d @ St).
  Proof.
    induction r as [| r' IH]; intros a0 tc Yt St Hid Htc HY HS Hc Hy.
    - rewrite c_wrap_0, iterR2_0. reflexivity.
    - rewrite c_wrap_S, last_leaf_zip3; [| exact Htc | exact HY | apply IsTree_wrap; assumption].
      unfold compile3, cApp3, cApp2. rewrite !cabs_correct. cbn [ceval Nat.eqb].
      rewrite Hc, Hy, iterR_idem by exact Hid.
      rewrite (IH a0 tc Yt St Hid Htc HY HS Hc Hy), iterR2_S. reflexivity.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* The Inductive Doubling Theorem!                                          *)
  (*                                                                          *)
  (* For every d >= 1 and every interior chain M 1 .. M (d + 1),              *)
  (* constructs a U-combinator W taking (p, w1, w) -> depth-d tree of U with  *)
  (* m = 2^(d-1):                                                             *)
  (*   (1) IsTree d (W @ p @ w1 @ w)                                          *)
  (*   (2) TreeValid d (fun p w => W @ p @ (h w (first_leaf d p)) @ (g w))    *)
  (*       for ANY g, h with h x x = g x (with map_tree d g on p!)            *)
  (*   (3) first_leaf d (W @ (diag_tup d a) @ w1 @ w) = iterL (M 1) m w1 a    *)
  (*   (4) last_leaf d  (W @ (diag_tup d a) @ w1 @ w) = iterR2 (M (d+1)) m a w*)
  (* ------------------------------------------------------------------------ *)

  Fixpoint pow2 (k : nat) : nat :=
    match k with
    | O    => 1
    | S k' => pow2 k' + pow2 k'
    end.

  Lemma pow2_pos : forall k, pow2 k >= 1.
  Proof. induction k; simpl; lia. Qed.

  (* Generalized TreeValid for (p, w1, w) where w1 is only substituted at leaf 1:
     TreeValidW d W says: for ANY map g : U and ANY h : U -> U -> U with (forall x, h x x = g @ x),
     TreeValid d (fun p w => W @ (c_map_tree d g @ p) @ (h w (c_first_leaf d @ p)) @ (g @ w))! *)
  Definition TreeValidW (d : nat) (W : U) : Prop :=
    forall (g : U) (h : U -> U -> U),
      (forall x, h x x = g @ x) ->
      TreeValid d (fun p w => W @ (c_map_tree d g @ p) @ (h w (c_first_leaf d @ p)) @ (g @ w)).

  (* Helper: c_map_tree composed with a combinator on Pair trees *)
  Lemma map_tree_comp : forall d g1 g2 g12 p,
    (forall x, g1 @ (g2 @ x) = g12 @ x) ->
    IsTree d p ->
    c_map_tree d g1 @ (c_map_tree d g2 @ p) = c_map_tree d g12 @ p.
  Proof.
    induction d as [| d' IH]; intros g1 g2 g12 p Hc Hp.
    - rewrite !map_tree_0. apply Hc.
    - destruct Hp as [pL [pR [-> [HL HR]]]].
      rewrite !map_tree_S. f_equal; [f_equal |]; apply IH; assumption.
  Qed.

  (* Parametrized map_tree: c_map2_tree d op @ param @ p applies (\x. op @ x @ param) to every leaf! *)
  Fixpoint c_map2_tree (d : nat) (op : U) : U :=
    match d with
    | O    => compile2 1 2 (cApp2 (CConst op) (CVar 2) (CVar 1))
    | S d' => compile2 1 2 (cApp2 (CConst Pair)
                (cApp2 (CConst (c_map2_tree d' op)) (CVar 1) (CApp (CConst Fst) (CVar 2)))
                (cApp2 (CConst (c_map2_tree d' op)) (CVar 1) (CApp (CConst Snd) (CVar 2))))
    end.

  Lemma map2_tree_0 : forall op param x,
    c_map2_tree 0 op @ param @ x = op @ x @ param.
  Proof.
    intros op param x. simpl. unfold compile2, cApp2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
  Qed.

  Lemma map2_tree_S : forall d op param pL pR,
    c_map2_tree (S d) op @ param @ (Pair @ pL @ pR) =
    Pair @ (c_map2_tree d op @ param @ pL) @ (c_map2_tree d op @ param @ pR).
  Proof.
    intros d op param pL pR. simpl. unfold compile2, cApp2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb].
    rewrite Fst_Pair, Snd_Pair. reflexivity.
  Qed.

  Lemma map2_eq_map : forall d op param p,
    IsTree d p ->
    c_map2_tree d op @ param @ p =
    c_map_tree d (compile1 1 (cApp2 (CConst op) (CVar 1) (CConst param))) @ p.
  Proof.
    induction d as [| d' IH]; intros op param p Hp.
    - rewrite map2_tree_0, map_tree_0. unfold compile1, cApp2.
      rewrite cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
    - destruct Hp as [pL [pR [-> [HL HR]]]].
      rewrite map2_tree_S, map_tree_S. f_equal; [f_equal |]; apply IH; assumption.
  Qed.

  (* Now define the REAL inductive c_W_ind using c_map2_tree! *)
  Fixpoint c_W_ind (d : nat) (M : nat -> U) : U :=
    match d with
    | O => compile3 1 2 3 (CVar 2)
    | S O =>
      compile3 1 2 3 (cApp2 (CConst Pair)
        (cApp3 (CConst (M 1)) (CVar 2) (CApp (CConst Fst) (CVar 1)) (CApp (CConst Snd) (CVar 1)))
        (cApp3 (CConst (M 2)) (CApp (CConst Fst) (CVar 1)) (CApp (CConst Snd) (CVar 1)) (CVar 3)))
    | S (S _ as d') =>
      let m := pow2 (d' - 1) in
      let W_prev  := c_W_ind d' M in
      let W_shift := c_W_ind d' (fun i => M (S i)) in
      let pL    := CApp (CConst Fst) (CVar 1) in
      let pR    := CApp (CConst Snd) (CVar 1) in
      let c1    := CApp (CConst (c_first_leaf d')) pL in
      let d_end := CApp (CConst (c_last_leaf d')) pR in
      let r1    := CApp (CConst (c_first_leaf d')) pR in
      let r2    := CApp (CConst (c_second_leaf d')) pR in
      let iterM2 := CConst (c_iterL (M 2) m) in
      let left_e :=
        cApp3 (CConst W_prev)
          (cApp2 (CConst (c_map2_tree d' (c_iterL (M 2) m))) d_end pL)
          (cApp3 (CConst (c_H (M 1) (M 2) m)) (CVar 2) c1 d_end)
          (cApp2 iterM2 (CVar 3) d_end) in
      let tau_c1 := cApp2 iterM2 c1 d_end in
      let tc_e   := CApp (CConst (c_diag_tup d')) tau_c1 in
      let Y1_e   := cApp2 (CConst (c_iterL (M 2) (m - 1))) (cApp3 (CConst (M 2)) (CVar 3) r1 r2) d_end in
      let Yr_e   := cApp2 (CConst (c_iterL (M 2) (m - 1))) (cApp3 (CConst (M 3)) r1 r2 r2) d_end in
      let Y_e    := cApp2 (CConst (c_first_override d')) Y1_e Yr_e in
      let S_e    := cApp3 (CConst W_shift) pR (CVar 3) (CVar 3) in
      let right_e := cApp3 (CConst (c_wrap d' (M (S (S d'))) m)) tc_e Y_e S_e in
      compile3 1 2 3 (cApp2 (CConst Pair) left_e right_e)
    end.

  Lemma c_W_ind_1 : forall M x1 x2 w1 w,
    c_W_ind 1 M @ (Pair @ x1 @ x2) @ w1 @ w =
    Pair @ (M 1 @ w1 @ x1 @ x2) @ (M 2 @ x1 @ x2 @ w).
  Proof.
    intros M x1 x2 w1 w. simpl. unfold compile3, cApp2, cApp3.
    rewrite !cabs_correct. cbn [ceval Nat.eqb].
    rewrite !Fst_Pair, !Snd_Pair. reflexivity.
  Qed.

  Lemma c_W_ind_SS : forall d'' M pL pR w1 w,
    c_W_ind (S (S d'')) M @ (Pair @ pL @ pR) @ w1 @ w =
    Pair
      @ (c_W_ind (S d'') M
           @ (c_map2_tree (S d'') (c_iterL (M 2) (pow2 (S d'' - 1))) @ (c_last_leaf (S d'') @ pR) @ pL)
           @ (c_H (M 1) (M 2) (pow2 (S d'' - 1)) @ w1 @ (c_first_leaf (S d'') @ pL) @ (c_last_leaf (S d'') @ pR))
           @ (c_iterL (M 2) (pow2 (S d'' - 1)) @ w @ (c_last_leaf (S d'') @ pR)))
      @ (c_wrap (S d'') (M (S (S (S d'')))) (pow2 (S d'' - 1))
           @ (diag_tup (S d'') (c_iterL (M 2) (pow2 (S d'' - 1)) @ (c_first_leaf (S d'') @ pL) @ (c_last_leaf (S d'') @ pR)))
           @ (c_first_override (S d'')
                @ (c_iterL (M 2) (pow2 (S d'' - 1) - 1) @ (M 2 @ w @ (c_first_leaf (S d'') @ pR) @ (c_second_leaf (S d'') @ pR)) @ (c_last_leaf (S d'') @ pR))
                @ (c_iterL (M 2) (pow2 (S d'' - 1) - 1) @ (M 3 @ (c_first_leaf (S d'') @ pR) @ (c_second_leaf (S d'') @ pR) @ (c_second_leaf (S d'') @ pR)) @ (c_last_leaf (S d'') @ pR)))
           @ (c_W_ind (S d'') (fun i => M (S i)) @ pR @ w @ w)).
  Proof.
    intros d'' M pL pR w1 w.
    cbv zeta. cbn [c_W_ind]. cbv zeta. unfold compile3, cApp2, cApp3.
    rewrite !cabs_correct. cbn [ceval Nat.eqb].
    rewrite !Fst_Pair, !Snd_Pair, c_diag_tup_spec. reflexivity.
  Qed.

  (* Main Inductive Lemma: ALL FOUR properties of c_W_ind d M simultaneously! *)
  Lemma c_W_ind_spec : forall d M,
    d >= 1 ->
    HM_interior d M ->
    let W := c_W_ind d M in
    let m := pow2 (d - 1) in
    (forall p w1 w, IsTree d p -> IsTree d (W @ p @ w1 @ w)) /\
    TreeValidW d W /\
    (forall a w1 w, c_first_leaf d @ (W @ (diag_tup d a) @ w1 @ w) = c_iterL (M 1) m @ w1 @ a) /\
    (forall a w1 w, c_last_leaf d @ (W @ (diag_tup d a) @ w1 @ w) = c_iterR2 (M (S d)) m @ a @ w).
  Proof.
    induction d as [| d' IH]; intros M Hd HM; [lia |].
    destruct d' as [| d''].
    - (* Base case d = 1 (n = 2, m = 1) *)
      destruct HM as [Hst Hid].
      split; [| split; [| split]].
      + intros p w1 w Hp. destruct Hp as [x1 [x2 [-> _]]].
        rewrite c_W_ind_1. simpl. eexists _, _; auto.
      + intros g h Hhg x1 x2.
        rewrite map_tree_S, !map_tree_0, first_leaf_S, first_leaf_0.
        rewrite !c_W_ind_1, Fst_Pair, Snd_Pair, Hhg.
        apply Hst. lia.
      + intros a w1 w. simpl diag_tup. rewrite c_W_ind_1, first_leaf_S, first_leaf_0.
        change (pow2 (1 - 1)) with 1. rewrite iterL_S, iterL_0. reflexivity.
      + intros a w1 w. simpl diag_tup. rewrite c_W_ind_1, last_leaf_S, last_leaf_0.
        change (pow2 (1 - 1)) with 1. rewrite iterR2_S, iterR2_0. reflexivity.
    - (* Inductive step d = S (S d''), let k' := S d'' >= 1 *)
      set (k' := S d'') in *.
      set (m := pow2 (k' - 1)) in *.
      assert (Hm_pos : m >= 1) by (unfold m; apply pow2_pos).
      assert (Hpow : pow2 (S k' - 1) = m + m).
      {
        replace (S k' - 1) with (S (k' - 1)) by lia.
        simpl pow2. reflexivity.
      }
      destruct (IH M ltac:(lia) (HM_interior_trunc k' M HM))
        as [HT_prev [HV_prev [HF_prev HL_prev]]].
      destruct (IH (fun i => M (S i)) ltac:(lia) (HM_interior_shift k' M HM))
        as [HT_sh [HV_sh [HF_sh HL_sh]]].
      destruct HM as [Hst Hid].
      split; [| split; [| split]].
      + (* (1) IsTree *)
        intros p w1 w Hp.
        destruct Hp as [pL [pR [-> [HpL HpR]]]].
        rewrite (c_W_ind_SS d'').
        eexists _, _. split; [reflexivity | split].
        * apply HT_prev. rewrite map2_eq_map by exact HpL. apply IsTree_map; exact HpL.
        * apply IsTree_wrap.
          -- apply IsTree_diag.
          -- apply IsTree_first_override.
          -- apply HT_sh; exact HpR.
      + (* (2) TreeValidW *)
        intros g h Hhg. repeat split.
        * (* Left half: fixed pR *)
          intros pR HpR.
          set (d_end := c_last_leaf k' @ (c_map_tree k' g @ pR)).
          set (tau_g := compile1 1 (cApp2 (CConst (c_iterL (M 2) m)) (CApp (CConst g) (CVar 1)) (CConst d_end))).
          assert (Htg : forall x, tau_g @ x = c_iterL (M 2) m @ (g @ x) @ d_end).
          { intro x. unfold tau_g, compile1, cApp2. rewrite cabs_correct. cbn [ceval Nat.eqb]. reflexivity. }
          set (h' := fun w x => c_H (M 1) (M 2) m @ (h w x) @ (g @ x) @ d_end).
          assert (Hh' : forall x, h' x x = tau_g @ x).
          {
            intro x. unfold h'. rewrite Hhg, Htg.
            apply c_H_unfold. apply Hst. lia.
          }
          eapply TreeValid_ext; [| apply (HV_prev tau_g h' Hh')].
          intros pL w HpL.
          rewrite map_tree_S, (c_W_ind_SS d''), Fst_Pair, first_leaf_S.
          rewrite first_leaf_map by exact HpL.
          rewrite map2_eq_map by (apply IsTree_map; exact HpL).
          rewrite (map_tree_comp k' _ g tau_g pL).
          -- unfold h'. rewrite Htg. reflexivity.
          -- intro x. unfold compile1, cApp2. rewrite cabs_correct. cbn [ceval Nat.eqb].
             symmetry. apply Htg.
          -- exact HpL.
        * (* Right half: fixed pL, composed via TreeValid_wrap *)
          intros pL HpL.
          set (c1g := c_first_leaf k' @ (c_map_tree k' g @ pL)).
          set (TC := fun pR (w : U) => diag_tup k' (c_iterL (M 2) m @ c1g @ (c_last_leaf k' @ (c_map_tree k' g @ pR)))).
          set (YB := fun pR (w : U) =>
            c_first_override k'
              @ (c_iterL (M 2) (m - 1) @ (M 2 @ (g @ w) @ (c_first_leaf k' @ (c_map_tree k' g @ pR)) @ (c_second_leaf k' @ (c_map_tree k' g @ pR))) @ (c_last_leaf k' @ (c_map_tree k' g @ pR)))
              @ (c_iterL (M 2) (m - 1) @ (M 3 @ (c_first_leaf k' @ (c_map_tree k' g @ pR)) @ (c_second_leaf k' @ (c_map_tree k' g @ pR)) @ (c_second_leaf k' @ (c_map_tree k' g @ pR))) @ (c_last_leaf k' @ (c_map_tree k' g @ pR)))).
          set (SB := fun pR (w : U) => c_W_ind k' (fun i => M (S i)) @ (c_map_tree k' g @ pR) @ (g @ w) @ (g @ w)).
          eapply TreeValid_ext with (B1 := fun pR w => c_wrap k' (M (S (S k'))) m @ (TC pR w) @ (YB pR w) @ (SB pR w)).
          -- intros pR w HpR. rewrite map_tree_S, (c_W_ind_SS d''), Snd_Pair. reflexivity.
          -- apply TreeValid_wrap.
             ++ intros pR w _. apply IsTree_diag.
             ++ intros pR w _. apply IsTree_first_override.
             ++ intros pR w HpR. apply HT_sh, IsTree_map; exact HpR.
             ++ apply TreeValid_const_diag_fn.
             ++ (* TreeValid k' YB: proved directly by induction on k' >= 1! *)
                assert (HYB_gen : forall d0 (fn_d : U -> U),
                  d0 >= 1 ->
                  TreeValid d0 (fun pR w =>
                    c_first_override d0
                      @ (c_iterL (M 2) (m - 1) @ (M 2 @ (g @ w) @ (c_first_leaf d0 @ (c_map_tree d0 g @ pR)) @ (c_second_leaf d0 @ (c_map_tree d0 g @ pR))) @ (fn_d pR))
                      @ (c_iterL (M 2) (m - 1) @ (M 3 @ (c_first_leaf d0 @ (c_map_tree d0 g @ pR)) @ (c_second_leaf d0 @ (c_map_tree d0 g @ pR)) @ (c_second_leaf d0 @ (c_map_tree d0 g @ pR))) @ (fn_d pR)))).
                {
                  induction d0 as [| d1 IHd]; intros fn_d Hd0; [lia |].
                  destruct d1 as [| d2].
                  - intros x1 x2.
                    rewrite !first_override_S, !Fst_Pair, !Snd_Pair, !first_override_0.
                    cbn [diag_tup]. rewrite !map_tree_S, !map_tree_0, !first_leaf_S, !first_leaf_0, !second_leaf_1.
                    rewrite (Hst 2 ltac:(lia)). reflexivity.
                  - repeat split.
                    + intros qR HqR.
                      eapply TreeValid_ext; [| apply (IHd (fun qL => fn_d (Pair @ qL @ qR)) ltac:(lia))].
                      intros qL w HqL.
                      rewrite first_override_S, Fst_Pair, map_tree_S, first_leaf_S, second_leaf_SS. reflexivity.
                    + intros qL HqL.
                      eapply TreeValid_ext; [| apply (TreeValid_const_diag_fn (S d2) (fun qR =>
                        c_iterL (M 2) (m - 1) @ (M 3 @ (c_first_leaf (S d2) @ (c_map_tree (S d2) g @ qL)) @ (c_second_leaf (S d2) @ (c_map_tree (S d2) g @ qL)) @ (c_second_leaf (S d2) @ (c_map_tree (S d2) g @ qL))) @ (fn_d (Pair @ qL @ qR))))].
                      intros qR w HqR.
                      rewrite first_override_S, Snd_Pair, map_tree_S, first_leaf_S, second_leaf_SS. reflexivity.
                    + intros c0 a0 w.
                      rewrite first_override_S, Fst_Pair, Snd_Pair.
                      assert (Hlo : forall k v1 v2, k >= 1 -> c_last_leaf k @ (c_first_override k @ v1 @ v2) = v2).
                      {
                        intros k v1 v2 Hk. destruct k as [| k0]; [lia |].
                        rewrite first_override_S, last_leaf_S, last_leaf_diag. reflexivity.
                      }
                      rewrite Hlo by lia. rewrite first_leaf_diag. reflexivity.
                }
                apply HYB_gen; lia.
             ++ (* TreeValid k' SB: directly from HV_sh with h := \w _. g @ w! *)
                apply (HV_sh g (fun w _ => g @ w) (fun _ => eq_refl)).
        * (* E-bridge between left half and right half! *)
          intros c d0 w.
          rewrite map_tree_S, !map_tree_diag, (c_W_ind_SS d''), Fst_Pair, Snd_Pair.
          rewrite first_leaf_diag, last_leaf_diag, second_leaf_diag by lia.
          rewrite map2_eq_map by apply IsTree_diag.
          rewrite map_tree_diag.
          assert (Htc_eq : forall r,
            compile1 1 (cApp2 (CConst (c_iterL (M 2) r)) (CVar 1) (CConst (g @ d0))) @ (g @ c) =
            c_iterL (M 2) r @ (g @ c) @ (g @ d0)).
          { intro r. unfold compile1, cApp2. rewrite cabs_correct. cbn [ceval Nat.eqb]. reflexivity. }
          rewrite Htc_eq.
          change (S d'') with k'. change (pow2 (k' - 1)) with m.
          rewrite HL_prev.
          rewrite (iterR2_eq_iterR (M (S k')) (M (S (S k'))) m) by (apply Hst; lia).
          symmetry.
          eapply first_leaf_wrap with (c0 := c_iterL (M 2) m @ (g @ c) @ (g @ d0))
                                      (y0 := c_iterL (M 2) m @ (g @ w) @ (g @ d0)).
          -- apply IsTree_diag.
          -- apply IsTree_first_override.
          -- apply HT_sh, IsTree_diag.
          -- apply first_leaf_diag.
          -- assert (Hfo : forall k v1 v2, c_first_leaf k @ (c_first_override k @ v1 @ v2) = v1).
             {
               induction k as [| k0 IHk]; intros v1 v2.
               - rewrite first_leaf_0, first_override_0. reflexivity.
               - rewrite first_override_S, first_leaf_S. apply IHk.
             }
             rewrite Hfo, first_leaf_diag.
             replace (M 2 @ (g @ w) @ (g @ d0) @ (g @ d0))
               with (c_iterL (M 2) 1 @ (g @ w) @ (g @ d0))
               by (rewrite iterL_S, iterL_0; reflexivity).
             rewrite iterL_add. replace (m - 1 + 1) with m by lia. reflexivity.
          -- apply HF_sh.
      + (* (3) first_leaf at diag_tup (S k') a *)
        intros a w1 w.
        change (diag_tup (S k') a) with (Pair @ diag_tup k' a @ diag_tup k' a).
        rewrite (c_W_ind_SS d''), first_leaf_S, first_leaf_diag, last_leaf_diag.
        rewrite map2_eq_map by apply IsTree_diag.
        rewrite map_tree_diag.
        assert (Hta : forall r, compile1 1 (cApp2 (CConst (c_iterL (M 2) r)) (CVar 1) (CConst a)) @ a = a).
        {
          intro r. unfold compile1, cApp2. rewrite cabs_correct. cbn [ceval Nat.eqb].
          apply iterL_idem. apply Hid. lia.
        }
        rewrite Hta.
        change (S d'') with k'. change (pow2 (k' - 1)) with m.
        rewrite HF_prev.
        rewrite c_H_diag by (apply Hid; lia).
        rewrite iterL_add, Hpow. reflexivity.
      + (* (4) last_leaf at diag_tup (S k') a *)
        intros a w1 w.
        change (diag_tup (S k') a) with (Pair @ diag_tup k' a @ diag_tup k' a).
        rewrite (c_W_ind_SS d''), last_leaf_S, first_leaf_diag, last_leaf_diag, second_leaf_diag by lia.
        change (S d'') with k'. change (pow2 (k' - 1)) with m.
        rewrite (last_leaf_wrap k' (M (S (S k'))) m a).
        * rewrite HL_sh, iterR2_add, Hpow. reflexivity.
        * apply Hid. lia.
        * apply IsTree_diag.
        * apply IsTree_first_override.
        * apply HT_sh, IsTree_diag.
        * rewrite last_leaf_diag, iterL_idem; [reflexivity | apply Hid; lia].
        * assert (Hlo : forall k v1 v2, k >= 1 -> c_last_leaf k @ (c_first_override k @ v1 @ v2) = v2).
          {
            intros k v1 v2 Hk. destruct k as [| k0]; [lia |].
            rewrite first_override_S, last_leaf_S, last_leaf_diag. reflexivity.
          }
          rewrite Hlo by lia.
          rewrite (Hid 3 ltac:(lia)), iterL_idem; [reflexivity | apply Hid; lia].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* Section 5: Canonical Slot 1, RFD (id \in D), and All-n Inconsistency     *)
  (* ------------------------------------------------------------------------ *)

  Fixpoint c_S1 (d : nat) (M : nat -> U) : U :=
    match d with
    | O => compile2 1 2 (CVar 2)
    | S O =>
      compile2 1 2 (cApp2 (CConst Pair)
        (cApp3 (CConst (M 1)) (CVar 2) (CApp (CConst Fst) (CVar 1)) (CApp (CConst Snd) (CVar 1)))
        (cApp3 (CConst (M 2)) (CApp (CConst Fst) (CVar 1)) (CApp (CConst Snd) (CVar 1)) (CApp (CConst Snd) (CVar 1))))
    | S (S _ as d') =>
      compile2 1 2 (cApp2 (CConst Pair)
        (cApp2 (CConst (c_S1 d' M)) (CApp (CConst Fst) (CVar 1)) (CVar 2))
        (CApp (CConst (c_diag_tup d')) (CApp (CConst (c_first_leaf d')) (CApp (CConst Fst) (CVar 1)))))
    end.

  Lemma c_S1_1 : forall M x1 x2 w,
    c_S1 1 M @ (Pair @ x1 @ x2) @ w =
    Pair @ (M 1 @ w @ x1 @ x2) @ (M 2 @ x1 @ x2 @ x2).
  Proof.
    intros M x1 x2 w. simpl. unfold compile2, cApp2, cApp3.
    rewrite !cabs_correct. cbn [ceval Nat.eqb].
    rewrite !Fst_Pair, !Snd_Pair. reflexivity.
  Qed.

  Lemma c_S1_SS : forall d'' M pL pR w,
    c_S1 (S (S d'')) M @ (Pair @ pL @ pR) @ w =
    Pair @ (c_S1 (S d'') M @ pL @ w) @ (diag_tup (S d'') (c_first_leaf (S d'') @ pL)).
  Proof.
    intros d'' M pL pR w. cbn [c_S1]. unfold compile2, cApp2.
    rewrite !cabs_correct. cbn [ceval Nat.eqb].
    rewrite !Fst_Pair, c_diag_tup_spec. reflexivity.
  Qed.

  Lemma c_S1_spec : forall d M,
    d >= 1 ->
    HM_interior d M ->
    (forall p w, IsTree d p -> IsTree d (c_S1 d M @ p @ w)) /\
    TreeValid d (fun p w => c_S1 d M @ p @ w) /\
    (forall a w, c_first_leaf d @ (c_S1 d M @ (diag_tup d a) @ w) = M 1 @ w @ a @ a) /\
    (forall a w, c_last_leaf d @ (c_S1 d M @ (diag_tup d a) @ w) = a).
  Proof.
    induction d as [| d' IH]; intros M Hd HM; [lia |].
    destruct d' as [| d''].
    - destruct HM as [Hst Hid]. split; [| split; [| split]].
      + intros p w [x1 [x2 [-> _]]]. rewrite c_S1_1. simpl. eexists _, _; auto.
      + intros x1 x2. rewrite !c_S1_1, Fst_Pair, Snd_Pair. apply Hst. lia.
      + intros a w. simpl diag_tup. rewrite c_S1_1, first_leaf_S, first_leaf_0. reflexivity.
      + intros a w. simpl diag_tup. rewrite c_S1_1, last_leaf_S, last_leaf_0. apply Hid. lia.
    - set (k' := S d'') in *.
      destruct (IH M ltac:(lia) (HM_interior_trunc k' M HM)) as [HT [HV [HF HL]]].
      split; [| split; [| split]].
      + intros p w [pL [pR [-> [HpL _]]]].
        rewrite (c_S1_SS d''). eexists _, _. split; [reflexivity | split; [apply HT; exact HpL | apply IsTree_diag]].
      + repeat split.
        * intros pR _. eapply TreeValid_ext; [| exact HV].
          intros pL w _. rewrite (c_S1_SS d''), Fst_Pair. reflexivity.
        * intros pL _. eapply TreeValid_ext; [| apply (TreeValid_const_diag k' (c_first_leaf k' @ pL))].
          intros pR w _. rewrite (c_S1_SS d''), Snd_Pair. reflexivity.
        * intros c d0 w. rewrite (c_S1_SS d''), Fst_Pair, Snd_Pair.
          change (S d'') with k'. rewrite HL, first_leaf_diag, first_leaf_diag. reflexivity.
      + intros a w.
        change (diag_tup (S k') a) with (Pair @ diag_tup k' a @ diag_tup k' a).
        rewrite (c_S1_SS d''), first_leaf_S. apply HF.
      + intros a w.
        change (diag_tup (S k') a) with (Pair @ diag_tup k' a @ diag_tup k' a).
        rewrite (c_S1_SS d''), last_leaf_S. change (S d'') with k'.
        rewrite last_leaf_diag, first_leaf_diag. reflexivity.
  Qed.

  (* Full Order-n Hagemann-Mitschke chain axioms ((n+1)-permutability) *)
  Definition HM_chain (n : nat) (M : nat -> U) : Prop :=
    (forall x y, M 1 @ x @ y @ y = x) /\
    (forall i, 1 <= i < n -> forall x y, M i @ x @ x @ y = M (S i) @ x @ y @ y) /\
    (forall x y, M n @ x @ x @ y = y).

  Lemma HM_chain_idem : forall n M,
    n >= 1 -> HM_chain n M -> forall i, 1 <= i <= n -> forall x, M i @ x @ x @ x = x.
  Proof.
    intros n M Hn [Hhead [Hstep Hlast]] i Hi x.
    induction i as [| i' IH]; [lia |].
    destruct i' as [| i''].
    - apply Hhead.
    - rewrite <- (Hstep (S i'') ltac:(lia)). apply IH. lia.
  Qed.

  Lemma HM_chain_interior : forall n M,
    n >= 2 -> HM_chain n M -> HM_interior (n - 1) M.
  Proof.
    intros n M Hn HM. split.
    - intros i Hi. destruct HM as [_ [Hst _]]. apply Hst. lia.
    - intros i Hi. apply (HM_chain_idem n M ltac:(lia) HM). lia.
  Qed.

  Definition diag (f : U) : U :=
    Y @ compile1 0 (cApp2 (CConst f) (CVar 0) (CVar 0)).

  Definition rfd (f a : U) : U :=
    Y @ compile1 0 (cApp2 (CConst f) (CConst a) (CVar 0)).

  (* Theorem 1: Residual-Free Diagonal (id \in D) holds for EVERY order n >= 2! *)
  Theorem hm_all_n_rfd : forall n M,
    n >= 2 -> HM_chain n M -> forall f : U, diag f = rfd f (diag f).
  Proof.
    intros n M Hn HM f.
    set (d := n - 1).
    assert (Hd : d >= 1) by lia.
    assert (HSd : S d = n) by lia.
    assert (HInt : HM_interior d M) by (apply HM_chain_interior; assumption).
    destruct (c_S1_spec d M Hd HInt) as [HS1T [HS1V [HS1F HS1L]]].
    destruct (c_W_ind_spec d M Hd HInt) as [HWT [HWV [HWF HWL]]].
    set (W := c_W_ind d M) in *.
    set (B_all := compile2 1 0
      (cApp2 (CConst (c_zip_tree d f))
        (cApp2 (CConst (c_S1 d M)) (CVar 1) (CVar 0))
        (cApp3 (CConst W) (CVar 1) (CVar 0) (CVar 0)))).
    assert (HB_app : forall p w,
      B_all @ p @ w = c_zip_tree d f @ (c_S1 d M @ p @ w) @ (W @ p @ w @ w)).
    { intros p w. unfold B_all, compile2, cApp2, cApp3. rewrite !cabs_correct. cbn [ceval Nat.eqb]. reflexivity. }
    destruct (tree_mutual_fixpoint d B_all) as [A HA].
    assert (HBV : TreeValid d (fun p w => B_all @ p @ w)).
    {
      eapply TreeValid_ext with (B1 := fun p w => c_zip_tree d f @ (c_S1 d M @ p @ w) @ (W @ p @ w @ w)).
      - intros p w _. symmetry. apply HB_app.
      - apply TreeValid_zip.
        + exact HS1T.
        + intros p w Hp. apply HWT; exact Hp.
        + exact HS1V.
        + apply (TreeValid_ext d
            (fun p w => W @ (c_map_tree d I0 @ p) @ (I0 @ w) @ (I0 @ w))
            (fun p w => W @ p @ w @ w));
            [| apply (HWV I0 (fun w _ => I0 @ w) (fun _ => eq_refl))].
          intros p w Hp.
          assert (HmapI : forall k q, IsTree k q -> c_map_tree k I0 @ q = q).
          {
            induction k as [| k' IHk]; intros q Hq.
            - rewrite map_tree_0. apply I0_law.
            - destruct Hq as [qL [qR [-> [HqL HqR]]]].
              rewrite map_tree_S, IHk, IHk by assumption. reflexivity.
          }
          rewrite (HmapI d p Hp), !I0_law. reflexivity.
    }
    destruct (tree_valid_collapse d B_all A Hd HBV HA) as [a Ha].
    destruct HM as [Hhead [_ Hlast]].
    assert (HiterL_head : forall r w, c_iterL (M 1) r @ w @ a = w).
    {
      induction r as [| r' IHr]; intro w.
      - apply iterL_0.
      - rewrite iterL_S, IHr, Hhead. reflexivity.
    }
    assert (HiterR2_last : forall r w, c_iterR2 (M n) r @ a @ w = w).
    {
      induction r as [| r' IHr]; intro w.
      - apply iterR2_0.
      - rewrite iterR2_S, IHr, Hlast. reflexivity.
    }
    assert (Hdiag_a : a = diag f).
    {
      rewrite <- (first_leaf_diag d a), <- Ha.
      rewrite (IsTreeFix_first_leaf d _ _ HA).
      unfold diag. apply Y_ext. intro w.
      unfold compile1, cApp2. rewrite !cabs_correct. cbn [ceval Nat.eqb].
      rewrite HB_app, Ha.
      rewrite first_leaf_zip by (auto using IsTree_diag).
      rewrite HS1F, HWF, Hhead, HiterL_head. reflexivity.
    }
    assert (Hrfd_a : a = rfd f a).
    {
      rewrite <- (last_leaf_diag d a) at 1.
      rewrite <- Ha at 1.
      rewrite (IsTreeFix_last_leaf d _ _ HA).
      unfold rfd. apply Y_ext. intro w.
      unfold compile1, cApp2. rewrite !cabs_correct. cbn [ceval Nat.eqb].
      rewrite HB_app, Ha.
      rewrite last_leaf_zip by (auto using IsTree_diag).
      rewrite HS1L, HWL, HSd, HiterR2_last. reflexivity.
    }
    rewrite <- Hdiag_a. exact Hrfd_a.
  Qed.

  (* Base link P(1): \mu z. M1 a a z = a (holds for EVERY n >= 1) *)
  Lemma hm_link_P1 : forall M,
    (forall x y, M 1 @ x @ y @ y = x) ->
    forall a : U, Y @ (M 1 @ a @ a) = a.
  Proof.
    intros M Hhead a.
    destruct (nesting_unfold (M 1 @ a)) as [H1 H2].
    set (B := Y @ compile1 1 (CApp (CConst Y) (CApp (CConst (M 1 @ a)) (CVar 1)))) in *.
    assert (HBa : B = a).
    { transitivity (M 1 @ a @ B @ B); [exact H2 | apply Hhead]. }
    symmetry. transitivity B; [symmetry; exact HBa |].
    transitivity (Y @ (M 1 @ a @ B)); [exact H1 | rewrite HBa; reflexivity].
  Qed.

  (* Theorem 2: Inconsistency of n-Permutability (Order-n HM) for EVERY n >= 1! *)
  Theorem hm_all_n_inconsistent : forall n M,
    n >= 1 -> HM_chain n M -> forall x y : U, x = y.
  Proof.
    intros n M Hn HM.
    destruct (Nat.eq_dec n 1) as [-> | Hneq].
    - (* n = 1 (Mal'cev) *)
      destruct HM as [Hhead [_ Hlast]].
      assert (Hyi : forall a, Y @ I0 = a).
      {
        intro a. transitivity (Y @ (M 1 @ a @ a)).
        - apply Y_ext. intro z. rewrite I0_law, Hlast. reflexivity.
        - apply hm_link_P1; exact Hhead.
      }
      intros x y. transitivity (Y @ I0); [symmetry; apply Hyi | apply Hyi].
    - (* n >= 2 *)
      assert (Hn2 : n >= 2) by lia.
      assert (Hrfd : forall f : U, diag f = rfd f (diag f))
        by (apply (hm_all_n_rfd n M Hn2 HM)).
      destruct HM as [Hhead [Hstep Hlast]].
      (* Chain ladder P(j) : forall a, Y @ (M j @ a @ a) = a for all 1 <= j <= n *)
      assert (Hchain : forall j, 1 <= j <= n -> forall a : U, Y @ (M j @ a @ a) = a).
      {
        intro j. induction j as [| j' IH]; [lia |].
        intros Hj a. destruct j' as [| j''].
        - apply hm_link_P1; exact Hhead.
        - assert (HPj : Y @ (M (S j'') @ a @ a) = a) by (apply IH; lia).
          assert (Hdiag : diag (M (S (S j'')) @ a) = a).
          {
            transitivity (Y @ (M (S j'') @ a @ a)); [| exact HPj].
            unfold diag. apply Y_ext. intro z.
            unfold compile1, cApp2. rewrite cabs_correct. cbn [ceval Nat.eqb].
            symmetry. apply Hstep. lia.
          }
          transitivity (rfd (M (S (S j'')) @ a) a).
          + unfold rfd. apply Y_ext. intro z.
            unfold compile1, cApp2. rewrite cabs_correct. cbn [ceval Nat.eqb]. reflexivity.
          + rewrite <- Hdiag at 2. rewrite <- Hrfd. exact Hdiag.
      }
      assert (Hyi : forall a : U, Y @ I0 = a).
      {
        intro a. transitivity (Y @ (M n @ a @ a)).
        - apply Y_ext. intro z. rewrite I0_law, Hlast. reflexivity.
        - apply Hchain. lia.
      }
      intros x y. transitivity (Y @ I0); [symmetry; apply Hyi | apply Hyi].
  Qed.

End HM_AllN_Inconsistency.

Print Assumptions hm_all_n_rfd.
Print Assumptions hm_all_n_inconsistent.
