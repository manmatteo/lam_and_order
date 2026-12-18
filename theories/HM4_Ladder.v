(* ========================================================================== *)
(* Sound, Axiom-Free Mechanization of Salibra's Diagonal Monoid & Unital      *)
(* Ladder for Order-4 Hagemann-Mitschke (5-Permutability / T_5)               *)
(*                                                                            *)
(* Formalizes the positive results of Nino Salibra, Towards n = 5: The        *)
(* Diagonal Monoid and the Ladder (Dec 11, 2026) over the sound               *)
(* (S, K, Y, Y_ext) lambda-beta theory interface of Inconsistency_N3.v:       *)
(*                                                                            *)
(*   1. in_D_comp        : the diagonal monoid D is closed under composition  *)
(*   2. twisted_diag_in_D: Salibra's Twisted Diagonal Theorem (Thm 3.1(b))    *)
(*   3. hm4_phi3_sq_in_D : phi_3^2 \in D via Inconsistency_N3's 4-way Bekic   *)
(*                         system (valid for every n >= 4)                    *)
(*   4. iter_phi_unital  : for any chain tail (M_{k-1}, M_k), every iterate   *)
(*                         phi_{k-1}^m (m >= 1) is unital                     *)
(*   5. general_ladder   : Salibra's Lemma 4 (R_j(zeta) -> R_{j+1}(h))        *)
(*   6. hm4_mu_in_D_eq   : Salibra's Theorem 5 for 5-permutability (T_5):     *)
(*                         for every h \in D and a, Y @ (h a) = a;            *)
(*                         in particular:                                     *)
(*                           - hm4_link_P1   : \mu z. M1 a a z = \mu z. M2 a z z = a  *)
(*                           - hm4_link_P2   : \mu z. M2 a a z = \mu z. M3 a z z = a  *)
(*                           - hm4_mu_phi3_sq: \mu z. phi_3^2(z) = a          *)
(*                                                                            *)
(* Verified with Rocq 9.1.1:                                                  *)
(*   Print Assumptions hm4_mu_in_D_eq -> Closed under the global context.     *)
(* ========================================================================== *)

Require Import Setoid.

Fixpoint eqb_nat (n m : nat) : bool :=
  match n, m with
  | O, O => true
  | Datatypes.S n', Datatypes.S m' => eqb_nat n' m'
  | _, _ => false
  end.

Section HM4_Ladder_Sec.

  Context {U : Type}.
  Variable app : U -> U -> U.
  Variables S K Y : U.

  Local Infix "@" := app (at level 50, left associativity).

  Hypothesis K_law : forall x y, K @ x @ y = x.
  Hypothesis S_law : forall x y z, S @ x @ y @ z = (x @ z) @ (y @ z).
  Hypothesis Y_law : forall f, Y @ f = f @ (Y @ f).
  Hypothesis Y_ext : forall f g, (forall x, f @ x = g @ x) -> Y @ f = Y @ g.

  Definition I0 : U := S @ K @ K.

  Lemma I0_law : forall x, I0 @ x = x.
  Proof.
    intro x. unfold I0. rewrite S_law, K_law. reflexivity.
  Qed.

  Lemma Y_const : forall c, Y @ (K @ c) = c.
  Proof.
    intro c. rewrite Y_law at 1. apply K_law.
  Qed.

  (* Internal S, K, I0 bracket-abstraction compiler *)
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
    | CVar y     => if eqb_nat x y then CConst I0 else CApp (CConst K) (CVar y)
    | CConst c   => CApp (CConst K) (CConst c)
    | CApp e1 e2 => CApp (CApp (CConst S) (cabs x e1)) (cabs x e2)
    end.

  Lemma cabs_correct : forall x e env v,
    ceval env (cabs x e) @ v = ceval (fun y => if eqb_nat x y then v else env y) e.
  Proof.
    intros x e.
    induction e as [y | c | e1 IHe1 e2 IHe2]; intros env v; simpl.
    - destruct (eqb_nat x y); [apply I0_law | apply K_law].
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
  Definition compile4 (x1 x2 x3 x4 : nat) (e : cexpr) : U :=
    ceval env0 (cabs x1 (cabs x2 (cabs x3 (cabs x4 e)))).

  (* 2-way mutual fixpoint derived strictly from S, K, Y_law *)
  Theorem mutual_fixpoint_2 :
    forall H1 H2 : U,
      exists A1 A2 : U,
        A1 = H1 @ A1 @ A2 /\
        A2 = H2 @ A1 @ A2.
  Proof.
    intros H1 H2.
    set (pi1 := compile2 1 2 (CVar 1)).
    set (pi2 := compile2 1 2 (CVar 2)).
    assert (Hpi1 : forall x1 x2, pi1 @ x1 @ x2 = x1).
    { intros. unfold pi1, compile2. rewrite !cabs_correct. simpl. reflexivity. }
    assert (Hpi2 : forall x1 x2, pi2 @ x1 @ x2 = x2).
    { intros. unfold pi2, compile2. rewrite !cabs_correct. simpl. reflexivity. }
    set (ap2 := fun H =>
      CApp (CApp (CConst H) (CApp (CVar 0) (CConst pi1)))
           (CApp (CVar 0) (CConst pi2))).
    set (step_tuple := compile2 0 1 (CApp (CApp (CVar 1) (ap2 H1)) (ap2 H2))).
    set (T := Y @ step_tuple).
    exists (T @ pi1), (T @ pi2).
    assert (HT : forall sel,
      T @ sel = sel @ (H1 @ (T @ pi1) @ (T @ pi2)) @ (H2 @ (T @ pi1) @ (T @ pi2))).
    {
      intro sel. unfold T at 1. rewrite Y_law at 1.
      unfold step_tuple, ap2, compile2. rewrite !cabs_correct. simpl. reflexivity.
    }
    split.
    - transitivity (pi1 @ (H1 @ (T @ pi1) @ (T @ pi2)) @ (H2 @ (T @ pi1) @ (T @ pi2)));
        [apply HT | apply Hpi1].
    - transitivity (pi2 @ (H1 @ (T @ pi1) @ (T @ pi2)) @ (H2 @ (T @ pi1) @ (T @ pi2)));
        [apply HT | apply Hpi2].
  Qed.

  (* 4-way mutual fixpoint derived strictly from S, K, Y_law *)
  Theorem mutual_fixpoint_4 :
    forall H1 H2 H3 H4 : U,
      exists A1 A2 A3 A4 : U,
        A1 = H1 @ A1 @ A2 @ A3 @ A4 /\
        A2 = H2 @ A1 @ A2 @ A3 @ A4 /\
        A3 = H3 @ A1 @ A2 @ A3 @ A4 /\
        A4 = H4 @ A1 @ A2 @ A3 @ A4.
  Proof.
    intros H1 H2 H3 H4.
    set (pi1 := compile4 1 2 3 4 (CVar 1)).
    set (pi2 := compile4 1 2 3 4 (CVar 2)).
    set (pi3 := compile4 1 2 3 4 (CVar 3)).
    set (pi4 := compile4 1 2 3 4 (CVar 4)).
    assert (Hpi1 : forall x1 x2 x3 x4, pi1 @ x1 @ x2 @ x3 @ x4 = x1).
    { intros. unfold pi1, compile4. rewrite !cabs_correct. simpl. reflexivity. }
    assert (Hpi2 : forall x1 x2 x3 x4, pi2 @ x1 @ x2 @ x3 @ x4 = x2).
    { intros. unfold pi2, compile4. rewrite !cabs_correct. simpl. reflexivity. }
    assert (Hpi3 : forall x1 x2 x3 x4, pi3 @ x1 @ x2 @ x3 @ x4 = x3).
    { intros. unfold pi3, compile4. rewrite !cabs_correct. simpl. reflexivity. }
    assert (Hpi4 : forall x1 x2 x3 x4, pi4 @ x1 @ x2 @ x3 @ x4 = x4).
    { intros. unfold pi4, compile4. rewrite !cabs_correct. simpl. reflexivity. }
    set (ap4 := fun H =>
      CApp (CApp (CApp (CApp (CConst H)
        (CApp (CVar 0) (CConst pi1)))
        (CApp (CVar 0) (CConst pi2)))
        (CApp (CVar 0) (CConst pi3)))
        (CApp (CVar 0) (CConst pi4))).
    set (step_tuple := compile2 0 1
      (CApp (CApp (CApp (CApp (CVar 1) (ap4 H1)) (ap4 H2)) (ap4 H3)) (ap4 H4))).
    set (T := Y @ step_tuple).
    exists (T @ pi1), (T @ pi2), (T @ pi3), (T @ pi4).
    assert (HT : forall sel,
      T @ sel =
        sel
          @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
          @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
          @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
          @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))).
    {
      intro sel. unfold T at 1. rewrite Y_law at 1.
      unfold step_tuple, ap4, compile2. rewrite !cabs_correct. simpl. reflexivity.
    }
    repeat split.
    - transitivity (pi1 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4)));
        [apply HT | apply Hpi1].
    - transitivity (pi2 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4)));
        [apply HT | apply Hpi2].
    - transitivity (pi3 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4)));
        [apply HT | apply Hpi3].
    - transitivity (pi4 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                        @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4)));
        [apply HT | apply Hpi4].
  Qed.

  (* ======================================================================== *)
  (* Section 1: The Diagonal Monoid D (Salibra Lemma 1 & Thm 3.1(b))          *)
  (* ======================================================================== *)

  Definition diag (f : U) : U :=
    Y @ compile1 0 (CApp (CApp (CConst f) (CVar 0)) (CVar 0)).

  Definition diag_res (f a g : U) : U :=
    Y @ compile1 0 (CApp (CApp (CConst f) (CConst a)) (CApp (CConst g) (CVar 0))).

  (* A parametric family h : U -> U belongs to the diagonal monoid D iff
     for every binary f, a = \mu w. f w w = \mu w. f a (h a @ w). *)
  Definition in_D (h : U -> U) : Prop :=
    forall f : U, diag f = diag_res f (diag f) (h (diag f)).

  Definition comp_fam (h1 h2 : U -> U) : U -> U :=
    fun a => compile1 0 (CApp (CConst (h1 a)) (CApp (CConst (h2 a)) (CVar 0))).

  Lemma comp_fam_app : forall h1 h2 a w, comp_fam h1 h2 a @ w = h1 a @ (h2 a @ w).
  Proof.
    intros h1 h2 a w. unfold comp_fam, compile1. rewrite cabs_correct. simpl. reflexivity.
  Qed.

  (* Lemma 1: D is closed under composition. *)
  Lemma in_D_comp : forall h1 h2, in_D h1 -> in_D h2 -> in_D (comp_fam h1 h2).
  Proof.
    intros h1 h2 H1 H2 f.
    set (a := diag f).
    set (f2 := compile2 1 2 (CApp (CApp (CConst f) (CConst a)) (CApp (CConst (h1 a)) (CVar 2)))).
    assert (Hf2 : forall u v, f2 @ u @ v = f @ a @ (h1 a @ v)).
    { intros u v. unfold f2, compile2. rewrite !cabs_correct. simpl. reflexivity. }
    assert (Hdiag2 : diag f2 = a).
    {
      unfold a. transitivity (diag_res f (diag f) (h1 (diag f))).
      - unfold diag, diag_res. apply Y_ext. intro w.
        unfold compile1. rewrite !cabs_correct. simpl. apply Hf2.
      - symmetry. apply H1.
    }
    transitivity (diag f2); [symmetry; exact Hdiag2 |].
    transitivity (diag_res f2 (diag f2) (h2 (diag f2))); [apply H2 |].
    rewrite Hdiag2.
    unfold diag_res. apply Y_ext. intro w.
    unfold compile1. rewrite !cabs_correct. simpl.
    rewrite Hf2, comp_fam_app. reflexivity.
  Qed.

  (* Nesting helper (Salibra Lemma 2.4(1)):
     if B = \mu y. \mu z. h y z = Y (\y. Y (h y)), then B = Y (h B) and B = h B B. *)
  Lemma nesting_unfold : forall h : U,
    let B := Y @ compile1 1 (CApp (CConst Y) (CApp (CConst h) (CVar 1))) in
    B = Y @ (h @ B) /\ B = h @ B @ B.
  Proof.
    intro h.
    set (F := compile1 1 (CApp (CConst Y) (CApp (CConst h) (CVar 1)))).
    set (B := Y @ F).
    assert (H1 : B = Y @ (h @ B)).
    {
      transitivity (F @ B); [unfold B; apply Y_law |].
      unfold F, compile1. rewrite cabs_correct. simpl. reflexivity.
    }
    split; [exact H1 |].
    transitivity (Y @ (h @ B)); [exact H1 |].
    rewrite Y_law at 1. f_equal. symmetry. exact H1.
  Qed.

  (* Twisted Diagonal Theorem (Salibra Theorem 3.1(b)):
     if t x a a = x and t a a b = s b a b, then theta_a(y) := s y a a lies in D. *)
  Theorem twisted_diag_in_D :
    forall t s : U,
      (forall x a, t @ x @ a @ a = x) ->
      (forall a b, t @ a @ a @ b = s @ b @ a @ b) ->
      in_D (fun a => compile1 0 (CApp (CApp (CApp (CConst s) (CVar 0)) (CConst a)) (CConst a))).
  Proof.
    intros t s Ht Hts f.
    set (w := CVar 0). set (a1 := CVar 1). set (a2 := CVar 2).
    set (P1 := CApp (CApp (CApp (CConst t) w) a1) a2).
    set (H1 := compile2 1 2 (CApp (CConst Y) (cabs 0 (CApp (CApp (CConst f) P1) P1)))).
    set (s_of := fun v => CApp (CApp (CApp (CConst s) v) a1) a2).
    set (H2 := compile2 1 2
      (CApp (CConst Y) (cabs 3 (CApp (CConst Y) (cabs 0
        (CApp (CApp (CConst f) (s_of (CVar 3))) (s_of w))))))).
    destruct (mutual_fixpoint_2 H1 H2) as [A [B [HA HB]]].

    set (G1 := fun x1 x2 =>
      ceval (fun y => if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y)
        (cabs 0 (CApp (CApp (CConst f) P1) P1))).
    assert (HG1 : forall x1 x2 u, G1 x1 x2 @ u = f @ (t @ u @ x1 @ x2) @ (t @ u @ x1 @ x2)).
    { intros. unfold G1, P1, w, a1, a2. rewrite cabs_correct. simpl. reflexivity. }
    assert (EA : A = Y @ G1 A B).
    { transitivity (H1 @ A @ B); [exact HA |]. unfold H1, G1, compile2. rewrite !cabs_correct. reflexivity. }

    set (hB := fun x1 x2 =>
      compile2 3 0 (CApp (CApp (CConst f)
        (CApp (CApp (CApp (CConst s) (CVar 3)) (CConst x1)) (CConst x2)))
        (CApp (CApp (CApp (CConst s) (CVar 0)) (CConst x1)) (CConst x2)))).
    assert (HhB : forall x1 x2 u v, hB x1 x2 @ u @ v = f @ (s @ u @ x1 @ x2) @ (s @ v @ x1 @ x2)).
    { intros. unfold hB, compile2. rewrite !cabs_correct. simpl. reflexivity. }
    assert (EB : B = Y @ compile1 1 (CApp (CConst Y) (CApp (CConst (hB A B)) (CVar 1)))).
    {
      transitivity (H2 @ A @ B); [exact HB |].
      unfold H2, compile2. rewrite !cabs_correct. cbn [ceval].
      apply Y_ext. intro y. unfold compile1. rewrite !cabs_correct. cbn [ceval].
      apply Y_ext. intro z. rewrite cabs_correct. simpl. rewrite HhB. reflexivity.
    }
    destruct (nesting_unfold (hB A B)) as [Hnest1 Hnest2].
    assert (UB1 : B = Y @ (hB A B @ B)) by (rewrite <- EB in Hnest1; exact Hnest1).
    assert (UB2 : B = hB A B @ B @ B).
    { transitivity (Y @ (hB A B @ B)); [exact UB1 | rewrite Y_law at 1; f_equal; symmetry; exact UB1]. }

    assert (HAB : A = B).
    {
      assert (UA : A = G1 A B @ A).
      { transitivity (Y @ G1 A B); [exact EA | rewrite Y_law at 1; f_equal; symmetry; exact EA]. }
      transitivity (G1 A B @ A); [exact UA |].
      symmetry. transitivity (hB A B @ B @ B); [exact UB2 |].
      rewrite HG1, HhB, Hts. reflexivity.
    }
    assert (HA_diag : diag f = A).
    {
      symmetry. transitivity (Y @ G1 A B); [exact EA |].
      rewrite <- HAB. unfold diag. apply Y_ext. intro u.
      unfold compile1. rewrite cabs_correct. simpl. rewrite HG1, Ht. reflexivity.
    }
    transitivity A; [exact HA_diag |].
    transitivity B; [exact HAB |].
    transitivity (Y @ (hB A B @ B)); [exact UB1 |].
    rewrite <- HAB, <- HA_diag.
    unfold diag_res. apply Y_ext. intro u.
    unfold compile1. rewrite cabs_correct. cbn [ceval]. rewrite cabs_correct. simpl.
    rewrite HhB, <- Hts, Ht. reflexivity.
  Qed.

  (* ======================================================================== *)
  (* Section 2: Order-4 Hagemann-Mitschke Chain (5-Permutability / T_5)       *)
  (* ======================================================================== *)

  Variables M1 M2 M3 M4 : U.

  Hypothesis H4_head  : forall x y, M1 @ x @ y @ y = x.
  Hypothesis H4_step1 : forall x y, M1 @ x @ x @ y = M2 @ x @ y @ y.
  Hypothesis H4_step2 : forall x y, M2 @ x @ x @ y = M3 @ x @ y @ y.
  Hypothesis H4_step3 : forall x y, M3 @ x @ x @ y = M4 @ x @ y @ y.
  Hypothesis H4_last  : forall x y, M4 @ x @ x @ y = y.

  Lemma M1_idem : forall x, M1 @ x @ x @ x = x.
  Proof. intro x. apply H4_head. Qed.

  Lemma M2_idem : forall x, M2 @ x @ x @ x = x.
  Proof. intro x. rewrite <- H4_step1. apply H4_head. Qed.

  Lemma M3_idem : forall x, M3 @ x @ x @ x = x.
  Proof. intro x. rewrite <- H4_step2. apply M2_idem. Qed.

  Lemma M4_idem : forall x, M4 @ x @ x @ x = x.
  Proof. intro x. apply H4_last. Qed.

  Definition cM1 (a b c : cexpr) : cexpr := CApp (CApp (CApp (CConst M1) a) b) c.
  Definition cM2 (a b c : cexpr) : cexpr := CApp (CApp (CApp (CConst M2) a) b) c.
  Definition cM3 (a b c : cexpr) : cexpr := CApp (CApp (CApp (CConst M3) a) b) c.
  Definition cM4 (a b c : cexpr) : cexpr := CApp (CApp (CApp (CConst M4) a) b) c.

  Definition phi1 (a : U) : U := M1 @ a @ a.
  Definition phi2 (a : U) : U := M2 @ a @ a.
  Definition phi3 (a : U) : U := M3 @ a @ a.
  Definition phi3_sq (a : U) : U :=
    compile1 0 (CApp (CApp (CApp (CConst M3) (CConst a)) (CConst a))
                     (CApp (CApp (CApp (CConst M3) (CConst a)) (CConst a)) (CVar 0))).

  Lemma phi3_sq_app : forall a w, phi3_sq a @ w = M3 @ a @ a @ (M3 @ a @ a @ w).
  Proof.
    intros a w. unfold phi3_sq, compile1. rewrite cabs_correct. simpl. reflexivity.
  Qed.

  (* Proposition 3 (Manighetti's 4-component system in T_n, n >= 4):
     Uses ONLY H4_head, H4_step1, H4_step2 (never H4_step3 or H4_last). *)
  Theorem hm4_phi3_sq_in_D : in_D phi3_sq.
  Proof.
    intro f.
    set (w  := CVar 0). set (a1 := CVar 1). set (a2 := CVar 2).
    set (a3 := CVar 3). set (a4 := CVar 4).
    set (P1_1 := cM1 w a1 a2).
    set (P1_2 := cM1 w a1 (cM2 a2 a3 a3)).
    set (P2_1 := cM2 a1 a2 a2).
    set (P2_2 := cM2 a1 (cM1 a2 w a3) (cM2 w a3 a3)).
    set (P3_1 := a1).
    set (P3_2 := cM2 a1 (cM1 a1 w a3) (cM2 w a3 a4)).
    set (P4_1 := a1).
    set (P4_2 := cM3 a1 (cM3 a3 a4 a4) (cM3 a3 a4 w)).
    set (mkH := fun p1 p2 =>
      compile4 1 2 3 4 (CApp (CConst Y) (cabs 0 (CApp (CApp (CConst f) p1) p2)))).
    set (H1 := mkH P1_1 P1_2). set (H2 := mkH P2_1 P2_2).
    set (H3 := mkH P3_1 P3_2). set (H4 := mkH P4_1 P4_2).
    destruct (mutual_fixpoint_4 H1 H2 H3 H4) as [A1 [A2 [A3 [A4 [HA1 [HA2 [HA3 HA4]]]]]]].

    set (mkB := fun p1 p2 x1 x2 x3 x4 =>
      ceval (fun y =>
        if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else
        if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y)
        (cabs 0 (CApp (CApp (CConst f) p1) p2))).
    set (B1 := mkB P1_1 P1_2). set (B2 := mkB P2_1 P2_2).
    set (B3 := mkB P3_1 P3_2). set (B4 := mkB P4_1 P4_2).

    assert (HH1 : forall x1 x2 x3 x4, H1 @ x1 @ x2 @ x3 @ x4 = Y @ B1 x1 x2 x3 x4).
    { intros. unfold H1, mkH, B1, mkB, compile4. rewrite !cabs_correct. reflexivity. }
    assert (HH2 : forall x1 x2 x3 x4, H2 @ x1 @ x2 @ x3 @ x4 = Y @ B2 x1 x2 x3 x4).
    { intros. unfold H2, mkH, B2, mkB, compile4. rewrite !cabs_correct. reflexivity. }
    assert (HH3 : forall x1 x2 x3 x4, H3 @ x1 @ x2 @ x3 @ x4 = Y @ B3 x1 x2 x3 x4).
    { intros. unfold H3, mkH, B3, mkB, compile4. rewrite !cabs_correct. reflexivity. }
    assert (HH4 : forall x1 x2 x3 x4, H4 @ x1 @ x2 @ x3 @ x4 = Y @ B4 x1 x2 x3 x4).
    { intros. unfold H4, mkH, B4, mkB, compile4. rewrite !cabs_correct. reflexivity. }

    assert (HB1 : forall x1 x2 x3 x4 u,
      B1 x1 x2 x3 x4 @ u = f @ (M1 @ u @ x1 @ x2) @ (M1 @ u @ x1 @ (M2 @ x2 @ x3 @ x3))).
    { intros. unfold B1, mkB, P1_1, P1_2, cM1, cM2, w, a1, a2, a3. rewrite cabs_correct. simpl. reflexivity. }
    assert (HB2 : forall x1 x2 x3 x4 u,
      B2 x1 x2 x3 x4 @ u = f @ (M2 @ x1 @ x2 @ x2) @ (M2 @ x1 @ (M1 @ x2 @ u @ x3) @ (M2 @ u @ x3 @ x3))).
    { intros. unfold B2, mkB, P2_1, P2_2, cM1, cM2, w, a1, a2, a3. rewrite cabs_correct. simpl. reflexivity. }
    assert (HB3 : forall x1 x2 x3 x4 u,
      B3 x1 x2 x3 x4 @ u = f @ x1 @ (M2 @ x1 @ (M1 @ x1 @ u @ x3) @ (M2 @ u @ x3 @ x4))).
    { intros. unfold B3, mkB, P3_1, P3_2, cM1, cM2, w, a1, a3, a4. rewrite cabs_correct. simpl. reflexivity. }
    assert (HB4 : forall x1 x2 x3 x4 u,
      B4 x1 x2 x3 x4 @ u = f @ x1 @ (M3 @ x1 @ (M3 @ x3 @ x4 @ x4) @ (M3 @ x3 @ x4 @ u))).
    { intros. unfold B4, mkB, P4_1, P4_2, cM3, w, a1, a3, a4. rewrite cabs_correct. simpl. reflexivity. }

    assert (EA1 : A1 = Y @ B1 A1 A2 A3 A4) by (transitivity (H1 @ A1 @ A2 @ A3 @ A4); [exact HA1 | apply HH1]).
    assert (EA2 : A2 = Y @ B2 A1 A2 A3 A4) by (transitivity (H2 @ A1 @ A2 @ A3 @ A4); [exact HA2 | apply HH2]).
    assert (EA3 : A3 = Y @ B3 A1 A2 A3 A4) by (transitivity (H3 @ A1 @ A2 @ A3 @ A4); [exact HA3 | apply HH3]).
    assert (EA4 : A4 = Y @ B4 A1 A2 A3 A4) by (transitivity (H4 @ A1 @ A2 @ A3 @ A4); [exact HA4 | apply HH4]).

    assert (HA12 : A1 = A2).
    {
      assert (U1 : A1 = B1 A1 A2 A3 A4 @ A1)
        by (transitivity (Y @ B1 A1 A2 A3 A4); [exact EA1 | rewrite Y_law at 1; f_equal; symmetry; exact EA1]).
      assert (U2 : A2 = B2 A1 A2 A3 A4 @ A2)
        by (transitivity (Y @ B2 A1 A2 A3 A4); [exact EA2 | rewrite Y_law at 1; f_equal; symmetry; exact EA2]).
      transitivity (B1 A1 A2 A3 A4 @ A1); [exact U1 |].
      symmetry. transitivity (B2 A1 A2 A3 A4 @ A2); [exact U2 |].
      rewrite HB1, HB2, !H4_step1. reflexivity.
    }
    assert (HA34 : A3 = A4).
    {
      assert (U3 : A3 = B3 A1 A2 A3 A4 @ A3)
        by (transitivity (Y @ B3 A1 A2 A3 A4); [exact EA3 | rewrite Y_law at 1; f_equal; symmetry; exact EA3]).
      assert (U4 : A4 = B4 A1 A2 A3 A4 @ A4)
        by (transitivity (Y @ B4 A1 A2 A3 A4); [exact EA4 | rewrite Y_law at 1; f_equal; symmetry; exact EA4]).
      transitivity (B3 A1 A2 A3 A4 @ A3); [exact U3 |].
      symmetry. transitivity (B4 A1 A2 A3 A4 @ A4); [exact U4 |].
      rewrite HB3, HB4, H4_head, !H4_step2. reflexivity.
    }
    assert (HA23 : A2 = A3).
    {
      assert (EA2' : A2 = Y @ B2 A1 A1 A3 A3)
        by (transitivity (Y @ B2 A1 A2 A3 A4); [exact EA2 | rewrite <- HA12, <- HA34; reflexivity]).
      assert (EA3' : A3 = Y @ B3 A1 A1 A3 A3)
        by (transitivity (Y @ B3 A1 A2 A3 A4); [exact EA3 | rewrite <- HA12, <- HA34; reflexivity]).
      transitivity (Y @ B2 A1 A1 A3 A3); [exact EA2' |].
      symmetry. transitivity (Y @ B3 A1 A1 A3 A3); [exact EA3' |].
      symmetry. apply Y_ext. intro u. rewrite HB2, HB3, M2_idem. reflexivity.
    }
    assert (H13 : A1 = A3) by (rewrite HA12, HA23; reflexivity).
    assert (H14 : A1 = A4) by (rewrite H13, HA34; reflexivity).
    assert (EA1' : A1 = Y @ B1 A1 A1 A1 A1)
      by (transitivity (Y @ B1 A1 A2 A3 A4); [exact EA1 | rewrite <- HA12, <- H13, <- H14; reflexivity]).
    assert (EA4' : A4 = Y @ B4 A1 A1 A1 A1)
      by (transitivity (Y @ B4 A1 A2 A3 A4); [exact EA4 | rewrite <- HA12, <- H13, <- H14; reflexivity]).

    assert (Hleft : diag f = A1).
    {
      symmetry. transitivity (Y @ B1 A1 A1 A1 A1); [exact EA1' |].
      symmetry. unfold diag. apply Y_ext. intro u.
      unfold compile1. rewrite cabs_correct. simpl.
      rewrite HB1, M2_idem, !H4_head. reflexivity.
    }
    assert (Hright : A4 = diag_res f A1 (phi3_sq A1)).
    {
      transitivity (Y @ B4 A1 A1 A1 A1); [exact EA4' |].
      unfold diag_res. apply Y_ext. intro u.
      unfold compile1. rewrite cabs_correct. simpl.
      rewrite HB4, M3_idem, phi3_sq_app. reflexivity.
    }
    transitivity A1; [exact Hleft |].
    transitivity A4; [exact H14 | rewrite Hleft; exact Hright].
  Qed.

  (* phi1 and phi2 belong to D as twists (Lemma 3.3 / 6.1). *)
  Lemma hm4_phi1_in_D : in_D phi1.
  Proof.
    set (s0 := compile3 0 1 2 (CApp (CApp (CApp (CConst M1) (CVar 1)) (CVar 1)) (CVar 0))).
    assert (Hs0 : forall y a b, s0 @ y @ a @ b = M1 @ a @ a @ y).
    { intros y a b. unfold s0, compile3. rewrite !cabs_correct. simpl. reflexivity. }
    assert (H1 : in_D (fun a => compile1 0 (CApp (CApp (CApp (CConst s0) (CVar 0)) (CConst a)) (CConst a)))).
    {
      apply twisted_diag_in_D with (t := M1).
      - intros x a. apply H4_head.
      - intros a b. rewrite Hs0. reflexivity.
    }
    intro f. transitivity (diag_res f (diag f)
      (compile1 0 (CApp (CApp (CApp (CConst s0) (CVar 0)) (CConst (diag f))) (CConst (diag f)))));
      [apply H1 |].
    unfold diag_res, phi1. apply Y_ext. intro w.
    unfold compile1. rewrite !cabs_correct. cbn [ceval]. rewrite !cabs_correct. simpl.
    rewrite Hs0. reflexivity.
  Qed.

  Lemma hm4_phi2_in_D : in_D phi2.
  Proof.
    set (s0 := compile3 0 1 2 (CApp (CApp (CApp (CConst M2) (CVar 1)) (CVar 2)) (CVar 0))).
    assert (Hs0 : forall y a b, s0 @ y @ a @ b = M2 @ a @ b @ y).
    { intros y a b. unfold s0, compile3. rewrite !cabs_correct. simpl. reflexivity. }
    assert (H2 : in_D (fun a => compile1 0 (CApp (CApp (CApp (CConst s0) (CVar 0)) (CConst a)) (CConst a)))).
    {
      apply twisted_diag_in_D with (t := M1).
      - intros x a. apply H4_head.
      - intros a b. rewrite Hs0. apply H4_step1.
    }
    intro f. transitivity (diag_res f (diag f)
      (compile1 0 (CApp (CApp (CApp (CConst s0) (CVar 0)) (CConst (diag f))) (CConst (diag f)))));
      [apply H2 |].
    unfold diag_res, phi2. apply Y_ext. intro w.
    unfold compile1. rewrite !cabs_correct. cbn [ceval]. rewrite !cabs_correct. simpl.
    rewrite Hs0. reflexivity.
  Qed.

  (* ======================================================================== *)
  (* Section 3: Unital Polynomials & the General Ladder (Salibra Lemma 4)     *)
  (* ======================================================================== *)

  Definition unital (zeta : U -> U) : Prop :=
    (forall a, zeta a @ a = a) /\
    exists r : U -> U,
      (forall a v, r a @ a @ v = v) /\
      (forall a z, r a @ z @ z = zeta a @ z).

  Definition R_link (M : U) (h : U -> U) : Prop :=
    forall a, Y @ compile1 0 (CApp (CApp (CApp (CConst M) (CConst a)) (CConst a))
                                   (CApp (CConst (h a)) (CVar 0))) = a.

  (* Base link P(1): \mu z. M1 a a z = a (Salibra Corollary 2.5). *)
  Lemma hm4_link_P1 : forall a, Y @ (M1 @ a @ a) = a.
  Proof.
    intro a.
    destruct (nesting_unfold (M1 @ a)) as [H1 H2].
    set (B := Y @ compile1 1 (CApp (CConst Y) (CApp (CConst (M1 @ a)) (CVar 1)))).
    assert (HBa : B = a).
    { transitivity (M1 @ a @ B @ B); [exact H2 | apply H4_head]. }
    symmetry. transitivity B; [symmetry; exact HBa |].
    transitivity (Y @ (M1 @ a @ B)); [exact H1 | rewrite HBa; reflexivity].
  Qed.

  (* Base of the ladder: R_2(h) holds for every h \in D. *)
  Lemma ladder_base_R2 : forall h, in_D h -> R_link M2 h.
  Proof.
    intros h Hh a.
    assert (Hdiag : diag (M2 @ a) = a).
    {
      transitivity (Y @ (M1 @ a @ a)); [| apply hm4_link_P1].
      unfold diag. apply Y_ext. intro w.
      unfold compile1. rewrite cabs_correct. simpl.
      symmetry. apply H4_step1.
    }
    transitivity (diag_res (M2 @ a) (diag (M2 @ a)) (h (diag (M2 @ a)))).
    - rewrite Hdiag. unfold diag_res. apply Y_ext. intro w.
      unfold compile1. rewrite !cabs_correct. simpl. reflexivity.
    - rewrite <- Hh. exact Hdiag.
  Qed.

  (* Inductive step of the ladder (Salibra Lemma 4):
     if zeta \in D is unital and R_j(zeta) holds, then R_{j+1}(h) holds for every h \in D. *)
  Lemma general_ladder_step :
    forall Mj Mj1 : U,
      (forall x y, Mj @ x @ x @ y = Mj1 @ x @ y @ y) ->
      forall zeta : U -> U,
        unital zeta ->
        R_link Mj zeta ->
        forall h : U -> U,
          in_D h ->
          R_link Mj1 h.
  Proof.
    intros Mj Mj1 Hstep zeta [Hzeta_a [r [Hr_a Hr_diag]]] HRj h Hh a.
    set (g := compile2 1 2
      (CApp (CApp (CApp (CConst Mj1) (CConst a))
                  (CApp (CConst (zeta a)) (CVar 1)))
            (CApp (CApp (CConst (r a)) (CVar 1)) (CVar 2)))).
    assert (Hg : forall u v, g @ u @ v = Mj1 @ a @ (zeta a @ u) @ (r a @ u @ v)).
    { intros u v. unfold g, compile2. rewrite !cabs_correct. simpl. reflexivity. }
    assert (Hdiag_g : diag g = a).
    {
      transitivity (Y @ compile1 0 (CApp (CApp (CApp (CConst Mj) (CConst a)) (CConst a))
                                         (CApp (CConst (zeta a)) (CVar 0))));
        [| apply HRj].
      unfold diag. apply Y_ext. intro z.
      unfold compile1. rewrite !cabs_correct. simpl.
      rewrite Hg, Hr_diag, Hstep. reflexivity.
    }
    transitivity (diag_res g (diag g) (h (diag g))).
    - rewrite Hdiag_g. unfold diag_res. apply Y_ext. intro z.
      unfold compile1. rewrite !cabs_correct. simpl.
      rewrite Hg, Hzeta_a, Hr_a. reflexivity.
    - rewrite <- Hh. exact Hdiag_g.
  Qed.

  (* Bonus general-n lemma: for ANY chain tail (Mp, Mlast) satisfying
     Mp x x y = Mlast x y y, Mlast x x y = y, Mp x x x = x,
     EVERY iterate phi_p^m (m >= 1) is unital! *)
  Fixpoint iter_app (phi : U) (m : nat) (e : cexpr) : cexpr :=
    match m with
    | O => e
    | Datatypes.S m' => CApp (CConst phi) (iter_app phi m' e)
    end.

  Lemma iter_app_eval : forall phi m e env,
    ceval env (iter_app phi m e) =
    (fix go k v := match k with O => v | Datatypes.S k' => phi @ go k' v end) m (ceval env e).
  Proof.
    intros phi m. induction m as [| m' IH]; intros e env; simpl.
    - reflexivity.
    - rewrite IH. reflexivity.
  Qed.

  Lemma iter_phi_unital :
    forall Mp Mlast : U,
      (forall x y, Mp @ x @ x @ y = Mlast @ x @ y @ y) ->
      (forall x y, Mlast @ x @ x @ y = y) ->
      (forall x, Mp @ x @ x @ x = x) ->
      forall m : nat,
        let phi_m := fun a => compile1 0 (iter_app (Mp @ a @ a) (Datatypes.S m) (CVar 0)) in
        unital phi_m.
  Proof.
    intros Mp Mlast Hstep Hlast Hidem m.
    induction m as [| m' [IHfix [r' [Hr'_a Hr'_diag]]]].
    - (* m = 0: phi_p^1 *)
      split.
      + intro a. unfold compile1. rewrite cabs_correct. simpl. apply Hidem.
      + exists (fun a => Mlast @ a). split.
        * intros a v. apply Hlast.
        * intros a z. unfold compile1. rewrite cabs_correct. simpl. symmetry. apply Hstep.
    - (* m = S m': phi_p^(m'+2) *)
      set (phi_prev := fun a => compile1 0 (iter_app (Mp @ a @ a) (Datatypes.S m') (CVar 0))).
      assert (Hstep_app : forall a z,
        compile1 0 (iter_app (Mp @ a @ a) (Datatypes.S (Datatypes.S m')) (CVar 0)) @ z =
        Mp @ a @ a @ (phi_prev a @ z)).
      {
        intros a z. unfold phi_prev, compile1.
        rewrite !cabs_correct. simpl. reflexivity.
      }
      split.
      + intro a. rewrite Hstep_app. unfold phi_prev. rewrite IHfix. apply Hidem.
      + exists (fun a =>
          compile2 1 2 (CApp (CApp (CApp (CConst Mlast) (CConst a))
                                   (CApp (CConst (phi_prev a)) (CVar 1)))
                             (CApp (CApp (CConst (r' a)) (CVar 1)) (CVar 2)))).
        split.
        * intros a v. unfold compile2. rewrite !cabs_correct. simpl.
          unfold phi_prev. rewrite IHfix, Hr'_a, Hlast. reflexivity.
        * intros a z. unfold compile2. rewrite !cabs_correct. cbn [ceval eqb_nat].
          rewrite Hr'_diag, Hstep_app. unfold phi_prev. symmetry. apply Hstep.
  Qed.

  (* Specifically for k = 4 (T_5): phi3_sq is unital! *)
  Lemma phi3_sq_unital : unital phi3_sq.
  Proof.
    split.
    - intro a. rewrite phi3_sq_app, !M3_idem. reflexivity.
    - exists (fun a =>
        compile2 1 2 (CApp (CApp (CApp (CConst M4) (CConst a))
                                 (CApp (CApp (CApp (CConst M3) (CConst a)) (CConst a)) (CVar 1)))
                           (CApp (CApp (CApp (CConst M4) (CConst a)) (CVar 1)) (CVar 2)))).
      split.
      + intros a v. unfold compile2. rewrite !cabs_correct. simpl.
        rewrite M3_idem, !H4_last. reflexivity.
      + intros a z. unfold compile2. rewrite !cabs_correct. simpl.
        rewrite <- H4_step3, <- H4_step3, phi3_sq_app. reflexivity.
  Qed.

  (* ======================================================================== *)
  (* Section 4: Salibra's Theorem 5 for T_5 (Order-4 HM / 5-Permutability)    *)
  (* ======================================================================== *)

  Theorem hm4_mu_in_D_eq : forall h : U -> U, in_D h -> forall a : U, Y @ (h a) = a.
  Proof.
    intros h Hh a.
    assert (HR2 : R_link M2 phi3_sq) by (apply ladder_base_R2; apply hm4_phi3_sq_in_D).
    assert (HR3 : R_link M3 phi3_sq).
    { apply general_ladder_step with (Mj := M2) (zeta := phi3_sq);
        [exact H4_step2 | exact phi3_sq_unital | exact HR2 | exact hm4_phi3_sq_in_D]. }
    assert (HR4 : R_link M4 h).
    { apply general_ladder_step with (Mj := M3) (zeta := phi3_sq);
        [exact H4_step3 | exact phi3_sq_unital | exact HR3 | exact Hh]. }
    transitivity (Y @ compile1 0 (CApp (CApp (CApp (CConst M4) (CConst a)) (CConst a))
                                       (CApp (CConst (h a)) (CVar 0)))).
    - apply Y_ext. intro z. unfold compile1. rewrite cabs_correct. simpl.
      symmetry. apply H4_last.
    - apply HR4.
  Qed.

  (* Link P(2) in T_5: \mu z. M2 a a z = a (equivalently \mu z. M3 a z z = a). *)
  Corollary hm4_link_P2 : forall a : U, Y @ (M2 @ a @ a) = a.
  Proof.
    intro a. exact (hm4_mu_in_D_eq phi2 hm4_phi2_in_D a).
  Qed.

  Corollary hm4_a3_eq : forall a : U,
    Y @ compile1 0 (CApp (CApp (CApp (CConst M3) (CConst a)) (CVar 0)) (CVar 0)) = a.
  Proof.
    intro a.
    transitivity (Y @ (M2 @ a @ a)); [| apply hm4_link_P2].
    apply Y_ext. intro z. unfold compile1. rewrite cabs_correct. simpl.
    symmetry. apply H4_step2.
  Qed.

  Corollary hm4_mu_phi3_sq : forall a : U, Y @ (phi3_sq a) = a.
  Proof.
    intro a. exact (hm4_mu_in_D_eq phi3_sq hm4_phi3_sq_in_D a).
  Qed.

  (* ======================================================================== *)
  (* Section 5: New 4-Component Compound-First-Arg Witness for phi3 \in D     *)
  (* and Closure of the Final Chain Link P(3) in T_5 (5-Permutability)        *)
  (*                                                                          *)
  (*   A1 = \mu w. f(M1 w A1 A2,   M1 w A1 (M3 A2 A3 A3))                     *)
  (*   A2 = \mu w. f(M2 A1 A2 A2,  M2 (M1 A1 A2 w) (M2 A2 w A3) (M3 w A3 A3)) *)
  (*   A3 = \mu w. f(A1,           M2 (M2 A1 w w)  (M2 A1 w A3) (M3 w A3 A4)) *)
  (*   A4 = \mu w. f(A1,           M3 (M2 A1 A3 A3) (M4 A3 A4 A4) (M4 A3 A4 w))*)
  (*                                                                          *)
  (* Proves phi3 \in D, and combined with hm4_mu_in_D_eq immediately closes   *)
  (* P(3): \mu z. M3 a a z = \mu z. M4 a z z = a!                             *)
  (* ======================================================================== *)

  Theorem hm4_phi3_in_D : in_D phi3.
  Proof.
    intro f.
    set (w  := CVar 0). set (a1 := CVar 1). set (a2 := CVar 2).
    set (a3 := CVar 3). set (a4 := CVar 4).
    set (P1_1 := cM1 w a1 a2).
    set (P1_2 := cM1 w a1 (cM3 a2 a3 a3)).
    set (P2_1 := cM2 a1 a2 a2).
    set (P2_2 := cM2 (cM1 a1 a2 w) (cM2 a2 w a3) (cM3 w a3 a3)).
    set (P3_1 := a1).
    set (P3_2 := cM2 (cM2 a1 w w) (cM2 a1 w a3) (cM3 w a3 a4)).
    set (P4_1 := a1).
    set (P4_2 := cM3 (cM2 a1 a3 a3) (cM4 a3 a4 a4) (cM4 a3 a4 w)).
    set (mkH := fun p1 p2 =>
      compile4 1 2 3 4 (CApp (CConst Y) (cabs 0 (CApp (CApp (CConst f) p1) p2)))).
    set (H1 := mkH P1_1 P1_2). set (H2 := mkH P2_1 P2_2).
    set (H3 := mkH P3_1 P3_2). set (H4 := mkH P4_1 P4_2).
    destruct (mutual_fixpoint_4 H1 H2 H3 H4) as [A1 [A2 [A3 [A4 [HA1 [HA2 [HA3 HA4]]]]]]].

    set (mkB := fun p1 p2 x1 x2 x3 x4 =>
      ceval (fun y =>
        if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else
        if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y)
        (cabs 0 (CApp (CApp (CConst f) p1) p2))).
    set (B1 := mkB P1_1 P1_2). set (B2 := mkB P2_1 P2_2).
    set (B3 := mkB P3_1 P3_2). set (B4 := mkB P4_1 P4_2).

    assert (HH1 : forall x1 x2 x3 x4, H1 @ x1 @ x2 @ x3 @ x4 = Y @ B1 x1 x2 x3 x4).
    { intros. unfold H1, mkH, B1, mkB, compile4. rewrite !cabs_correct. reflexivity. }
    assert (HH2 : forall x1 x2 x3 x4, H2 @ x1 @ x2 @ x3 @ x4 = Y @ B2 x1 x2 x3 x4).
    { intros. unfold H2, mkH, B2, mkB, compile4. rewrite !cabs_correct. reflexivity. }
    assert (HH3 : forall x1 x2 x3 x4, H3 @ x1 @ x2 @ x3 @ x4 = Y @ B3 x1 x2 x3 x4).
    { intros. unfold H3, mkH, B3, mkB, compile4. rewrite !cabs_correct. reflexivity. }
    assert (HH4 : forall x1 x2 x3 x4, H4 @ x1 @ x2 @ x3 @ x4 = Y @ B4 x1 x2 x3 x4).
    { intros. unfold H4, mkH, B4, mkB, compile4. rewrite !cabs_correct. reflexivity. }

    assert (HB1 : forall x1 x2 x3 x4 u,
      B1 x1 x2 x3 x4 @ u = f @ (M1 @ u @ x1 @ x2) @ (M1 @ u @ x1 @ (M3 @ x2 @ x3 @ x3))).
    { intros. unfold B1, mkB, P1_1, P1_2, cM1, cM3, w, a1, a2, a3. rewrite cabs_correct. simpl. reflexivity. }
    assert (HB2 : forall x1 x2 x3 x4 u,
      B2 x1 x2 x3 x4 @ u = f @ (M2 @ x1 @ x2 @ x2) @ (M2 @ (M1 @ x1 @ x2 @ u) @ (M2 @ x2 @ u @ x3) @ (M3 @ u @ x3 @ x3))).
    { intros. unfold B2, mkB, P2_1, P2_2, cM1, cM2, cM3, w, a1, a2, a3. rewrite cabs_correct. simpl. reflexivity. }
    assert (HB3 : forall x1 x2 x3 x4 u,
      B3 x1 x2 x3 x4 @ u = f @ x1 @ (M2 @ (M2 @ x1 @ u @ u) @ (M2 @ x1 @ u @ x3) @ (M3 @ u @ x3 @ x4))).
    { intros. unfold B3, mkB, P3_1, P3_2, cM2, cM3, w, a1, a3, a4. rewrite cabs_correct. simpl. reflexivity. }
    assert (HB4 : forall x1 x2 x3 x4 u,
      B4 x1 x2 x3 x4 @ u = f @ x1 @ (M3 @ (M2 @ x1 @ x3 @ x3) @ (M4 @ x3 @ x4 @ x4) @ (M4 @ x3 @ x4 @ u))).
    { intros. unfold B4, mkB, P4_1, P4_2, cM2, cM3, cM4, w, a1, a3, a4. rewrite cabs_correct. simpl. reflexivity. }

    assert (EA1 : A1 = Y @ B1 A1 A2 A3 A4) by (transitivity (H1 @ A1 @ A2 @ A3 @ A4); [exact HA1 | apply HH1]).
    assert (EA2 : A2 = Y @ B2 A1 A2 A3 A4) by (transitivity (H2 @ A1 @ A2 @ A3 @ A4); [exact HA2 | apply HH2]).
    assert (EA3 : A3 = Y @ B3 A1 A2 A3 A4) by (transitivity (H3 @ A1 @ A2 @ A3 @ A4); [exact HA3 | apply HH3]).
    assert (EA4 : A4 = Y @ B4 A1 A2 A3 A4) by (transitivity (H4 @ A1 @ A2 @ A3 @ A4); [exact HA4 | apply HH4]).

    (* Step 1: A1 = A2 by unfolding + H4_head + H4_step1 + H4_step2 *)
    assert (HA12 : A1 = A2).
    {
      assert (U1 : A1 = B1 A1 A2 A3 A4 @ A1)
        by (transitivity (Y @ B1 A1 A2 A3 A4); [exact EA1 | rewrite Y_law at 1; f_equal; symmetry; exact EA1]).
      assert (U2 : A2 = B2 A1 A2 A3 A4 @ A2)
        by (transitivity (Y @ B2 A1 A2 A3 A4); [exact EA2 | rewrite Y_law at 1; f_equal; symmetry; exact EA2]).
      transitivity (B1 A1 A2 A3 A4 @ A1); [exact U1 |].
      symmetry. transitivity (B2 A1 A2 A3 A4 @ A2); [exact U2 |].
      rewrite HB1, HB2, H4_head, H4_step2, !H4_step1. reflexivity.
    }

    (* Step 2: A3 = A4 by unfolding + H4_step2 + H4_step3 *)
    assert (HA34 : A3 = A4).
    {
      assert (U3 : A3 = B3 A1 A2 A3 A4 @ A3)
        by (transitivity (Y @ B3 A1 A2 A3 A4); [exact EA3 | rewrite Y_law at 1; f_equal; symmetry; exact EA3]).
      assert (U4 : A4 = B4 A1 A2 A3 A4 @ A4)
        by (transitivity (Y @ B4 A1 A2 A3 A4); [exact EA4 | rewrite Y_law at 1; f_equal; symmetry; exact EA4]).
      transitivity (B3 A1 A2 A3 A4 @ A3); [exact U3 |].
      symmetry. transitivity (B4 A1 A2 A3 A4 @ A4); [exact U4 |].
      rewrite HB3, HB4, H4_step3, H4_step2. reflexivity.
    }

    (* Step 3: A2 = A3 by Y_ext + H4_step1 (M1 A1 A1 u = M2 A1 u u!) *)
    assert (HA23 : A2 = A3).
    {
      assert (EA2' : A2 = Y @ B2 A1 A1 A3 A3)
        by (transitivity (Y @ B2 A1 A2 A3 A4); [exact EA2 | rewrite <- HA12, <- HA34; reflexivity]).
      assert (EA3' : A3 = Y @ B3 A1 A1 A3 A3)
        by (transitivity (Y @ B3 A1 A2 A3 A4); [exact EA3 | rewrite <- HA12, <- HA34; reflexivity]).
      transitivity (Y @ B2 A1 A1 A3 A3); [exact EA2' |].
      symmetry. transitivity (Y @ B3 A1 A1 A3 A3); [exact EA3' |].
      symmetry. apply Y_ext. intro u. rewrite HB2, HB3, M2_idem, H4_step1. reflexivity.
    }

    assert (H13 : A1 = A3) by (rewrite HA12, HA23; reflexivity).
    assert (H14 : A1 = A4) by (rewrite H13, HA34; reflexivity).
    assert (EA1' : A1 = Y @ B1 A1 A1 A1 A1)
      by (transitivity (Y @ B1 A1 A2 A3 A4); [exact EA1 | rewrite <- HA12, <- H13, <- H14; reflexivity]).
    assert (EA4' : A4 = Y @ B4 A1 A1 A1 A1)
      by (transitivity (Y @ B4 A1 A2 A3 A4); [exact EA4 | rewrite <- HA12, <- H13, <- H14; reflexivity]).

    assert (Hleft : diag f = A1).
    {
      symmetry. transitivity (Y @ B1 A1 A1 A1 A1); [exact EA1' |].
      symmetry. unfold diag. apply Y_ext. intro u.
      unfold compile1. rewrite cabs_correct. simpl.
      rewrite HB1, M3_idem, !H4_head. reflexivity.
    }
    assert (Hright : A4 = diag_res f A1 (phi3 A1)).
    {
      transitivity (Y @ B4 A1 A1 A1 A1); [exact EA4' |].
      unfold diag_res, phi3. apply Y_ext. intro u.
      unfold compile1. rewrite cabs_correct. simpl.
      rewrite HB4, M2_idem, M4_idem, H4_last. reflexivity.
    }
    transitivity A1; [exact Hleft |].
    transitivity A4; [exact H14 | rewrite Hleft; exact Hright].
  Qed.

  (* Link P(3) in T_5: \mu z. M3 a a z = a (equivalently \mu z. M4 a z z = a)! *)
  Corollary hm4_link_P3 : forall a : U, Y @ (M3 @ a @ a) = a.
  Proof.
    intro a. exact (hm4_mu_in_D_eq phi3 hm4_phi3_in_D a).
  Qed.

  Corollary hm4_a4_eq : forall a : U,
    Y @ compile1 0 (CApp (CApp (CApp (CConst M4) (CConst a)) (CVar 0)) (CVar 0)) = a.
  Proof.
    intro a.
    transitivity (Y @ (M3 @ a @ a)); [| apply hm4_link_P3].
    apply Y_ext. intro z. unfold compile1. rewrite cabs_correct. simpl.
    symmetry. apply H4_step3.
  Qed.

End HM4_Ladder_Sec.

Print Assumptions hm4_mu_in_D_eq.
Print Assumptions hm4_link_P2.
Print Assumptions hm4_phi3_in_D.
Print Assumptions hm4_link_P3.
Print Assumptions hm4_a4_eq.
Print Assumptions iter_phi_unital.
