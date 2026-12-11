(* ========================================================================== *)
(* Sound, Axiom-Free Inconsistency of the Order-3 Hagemann-Mitschke Chain     *)
(* (4-Permutability) in Untyped Lambda-Beta Theories                          *)
(*                                                                            *)
(* Main theorems:                                                             *)
(*   1. hm3_rfd : forall f : U, diag f = rfd f (diag f)                       *)
(*      Proves Piperno's Residual-Free Diagonal                               *)
(*        \mu w. f w w  =  \mu w. f (\mu u. f u u) w                          *)
(*      from an Order-3 HM chain (M1, M2, M3) via a 4-component hybrid        *)
(*      Bekic mutual fixpoint (A1, A2, A3, A4):                               *)
(*        - A1 = A2 by unfolding + H3_step1                                   *)
(*        - A3 = A4 by unfolding + H3_head + H3_step2                         *)
(*        - A2 = A3 by Y_ext (xi-congruence under \mu) once A1=A2 and A3=A4!  *)
(*                                                                            *)
(*   2. hm3_inconsistent : forall x y : U, x = y                              *)
(*      Every lambda-beta theory (or model of S, K, Y, Y_ext) admitting       *)
(*      4-permutable Mal'cev operators (M1, M2, M3) is trivial.               *)
(*                                                                            *)
(* Verified with Rocq 9.1.1:                                                  *)
(*   Print Assumptions hm3_inconsistent -> Closed under the global context.   *)
(* ========================================================================== *)

Require Import Setoid.

Fixpoint eqb_nat (n m : nat) : bool :=
  match n, m with
  | O, O => true
  | Datatypes.S n', Datatypes.S m' => eqb_nat n' m'
  | _, _ => false
  end.

Section HM3_Inconsistency.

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
    - destruct (eqb_nat x y).
      + apply I0_law.
      + apply K_law.
    - apply K_law.
    - rewrite S_law, IHe1, IHe2. reflexivity.
  Qed.

  Definition env0 : nat -> U := fun _ => I0.

  Definition compile1 (x1 : nat) (e : cexpr) : U :=
    ceval env0 (cabs x1 e).
  Definition compile2 (x1 x2 : nat) (e : cexpr) : U :=
    ceval env0 (cabs x1 (cabs x2 e)).
  Definition compile4 (x1 x2 x3 x4 : nat) (e : cexpr) : U :=
    ceval env0 (cabs x1 (cabs x2 (cabs x3 (cabs x4 e)))).

  (* 4-way mutual fixpoint derived strictly from S, K, and Y_law *)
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

    set (t1 := CApp (CVar 0) (CConst pi1)).
    set (t2 := CApp (CVar 0) (CConst pi2)).
    set (t3 := CApp (CVar 0) (CConst pi3)).
    set (t4 := CApp (CVar 0) (CConst pi4)).
    set (ap4 := fun H => CApp (CApp (CApp (CApp (CConst H) t1) t2) t3) t4).
    set (step_tuple :=
      compile2 0 1
        (CApp (CApp (CApp (CApp (CVar 1) (ap4 H1)) (ap4 H2)) (ap4 H3)) (ap4 H4))).
    set (T := Y @ step_tuple).
    exists (T @ pi1), (T @ pi2), (T @ pi3), (T @ pi4).
    assert (HT : forall sel,
      T @ sel = sel @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                    @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                    @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))
                    @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4))).
    {
      intro sel. unfold T at 1. rewrite Y_law at 1.
      unfold step_tuple, ap4, t1, t2, t3, t4, compile2.
      rewrite !cabs_correct. simpl. reflexivity.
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

  (* Order-3 Hagemann-Mitschke Chain (4-permutability) *)
  Variables M1 M2 M3 : U.
  Hypothesis H3_head  : forall x y, M1 @ x @ y @ y = x.
  Hypothesis H3_step1 : forall x y, M1 @ x @ x @ y = M2 @ x @ y @ y.
  Hypothesis H3_step2 : forall x y, M2 @ x @ x @ y = M3 @ x @ y @ y.
  Hypothesis H3_last  : forall x y, M3 @ x @ x @ y = y.

  Lemma M2_idem : forall x, M2 @ x @ x @ x = x.
  Proof.
    intro x. rewrite <- H3_step1. apply H3_head.
  Qed.

  Definition cM1 (a b c : cexpr) : cexpr := CApp (CApp (CApp (CConst M1) a) b) c.
  Definition cM2 (a b c : cexpr) : cexpr := CApp (CApp (CApp (CConst M2) a) b) c.
  Definition cM3 (a b c : cexpr) : cexpr := CApp (CApp (CApp (CConst M3) a) b) c.

  (* diag f := Y (\w. f w w) *)
  Definition diag (f : U) : U :=
    Y @ compile1 0 (CApp (CApp (CConst f) (CVar 0)) (CVar 0)).

  (* rfd f a := Y (\w. f a w) *)
  Definition rfd (f a : U) : U :=
    Y @ compile1 0 (CApp (CApp (CConst f) (CConst a)) (CVar 0)).

  (* ======================================================================== *)
  (* Theorem 1: Residual-Free Diagonal (RFD) holds in Order 3                 *)
  (*                                                                          *)
  (* Ultra-compact 4-component witness:                                       *)
  (*   A1 = \mu w. f (M1 w A1 A2)   (M1 w A1 (M2 A2 A3 A3))                   *)
  (*   A2 = \mu w. f (M2 A1 A2 A2)  (M2 A1 (M1 A2 w A3) (M2 w A3 A3))         *)
  (*   A3 = \mu w. f A1             (M2 A1 (M1 A1 w A3) (M2 w A3 A4))         *)
  (*   A4 = \mu w. f A1             (M3 A1 (M3 A3 A4 A4) (M3 A3 A4 w))        *)
  (*                                                                          *)
  (* Notice that once A1 = A2 and A3 = A4 are proved by unfolding, the        *)
  (* Slot-2 bodies of A2 and A3 become SYNTACTICALLY IDENTICAL:               *)
  (*   M2 A1 (M1 A1 w A3) (M2 w A3 A3)                                        *)
  (* while Slot 1 reduces by M2 A1 A1 A1 = A1, so Y_ext merges A2 = A3!       *)
  (* ======================================================================== *)
  Theorem hm3_rfd : forall f : U, diag f = rfd f (diag f).
  Proof.
    intro f.
    set (w  := CVar 0).
    set (a1 := CVar 1).
    set (a2 := CVar 2).
    set (a3 := CVar 3).
    set (a4 := CVar 4).

    set (P1_1 := cM1 w a1 a2).
    set (P2_1 := cM2 a1 a2 a2).
    set (P3_1 := a1).
    set (P4_1 := a1).

    set (P1_2 := cM1 w a1 (cM2 a2 a3 a3)).
    set (P2_2 := cM2 a1 (cM1 a2 w a3) (cM2 w a3 a3)).
    set (P3_2 := cM2 a1 (cM1 a1 w a3) (cM2 w a3 a4)).
    set (P4_2 := cM3 a1 (cM3 a3 a4 a4) (cM3 a3 a4 w)).

    set (mkH := fun p1 p2 =>
      compile4 1 2 3 4
        (CApp (CConst Y) (cabs 0 (CApp (CApp (CConst f) p1) p2)))).

    set (H1 := mkH P1_1 P1_2).
    set (H2 := mkH P2_1 P2_2).
    set (H3 := mkH P3_1 P3_2).
    set (H4 := mkH P4_1 P4_2).

    destruct (mutual_fixpoint_4 H1 H2 H3 H4) as [A1 [A2 [A3 [A4 [HA1 [HA2 [HA3 HA4]]]]]]].

    set (B1 := fun x1 x2 x3 x4 =>
      ceval (fun y =>
        if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else
        if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y)
        (cabs 0 (CApp (CApp (CConst f) P1_1) P1_2))).
    set (B2 := fun x1 x2 x3 x4 =>
      ceval (fun y =>
        if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else
        if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y)
        (cabs 0 (CApp (CApp (CConst f) P2_1) P2_2))).
    set (B3 := fun x1 x2 x3 x4 =>
      ceval (fun y =>
        if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else
        if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y)
        (cabs 0 (CApp (CApp (CConst f) P3_1) P3_2))).
    set (B4 := fun x1 x2 x3 x4 =>
      ceval (fun y =>
        if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else
        if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y)
        (cabs 0 (CApp (CApp (CConst f) P4_1) P4_2))).

    assert (HH1 : forall x1 x2 x3 x4, H1 @ x1 @ x2 @ x3 @ x4 = Y @ B1 x1 x2 x3 x4).
    { intros. unfold H1, mkH, compile4. rewrite !cabs_correct. reflexivity. }
    assert (HH2 : forall x1 x2 x3 x4, H2 @ x1 @ x2 @ x3 @ x4 = Y @ B2 x1 x2 x3 x4).
    { intros. unfold H2, mkH, compile4. rewrite !cabs_correct. reflexivity. }
    assert (HH3 : forall x1 x2 x3 x4, H3 @ x1 @ x2 @ x3 @ x4 = Y @ B3 x1 x2 x3 x4).
    { intros. unfold H3, mkH, compile4. rewrite !cabs_correct. reflexivity. }
    assert (HH4 : forall x1 x2 x3 x4, H4 @ x1 @ x2 @ x3 @ x4 = Y @ B4 x1 x2 x3 x4).
    { intros. unfold H4, mkH, compile4. rewrite !cabs_correct. reflexivity. }

    assert (HB1 : forall x1 x2 x3 x4 u,
      B1 x1 x2 x3 x4 @ u =
      f @ (M1 @ u @ x1 @ x2) @ (M1 @ u @ x1 @ (M2 @ x2 @ x3 @ x3))).
    { intros. unfold B1, P1_1, P1_2, cM1, cM2, w, a1, a2, a3. rewrite cabs_correct. simpl. reflexivity. }

    assert (HB2 : forall x1 x2 x3 x4 u,
      B2 x1 x2 x3 x4 @ u =
      f @ (M2 @ x1 @ x2 @ x2) @ (M2 @ x1 @ (M1 @ x2 @ u @ x3) @ (M2 @ u @ x3 @ x3))).
    { intros. unfold B2, P2_1, P2_2, cM1, cM2, w, a1, a2, a3. rewrite cabs_correct. simpl. reflexivity. }

    assert (HB3 : forall x1 x2 x3 x4 u,
      B3 x1 x2 x3 x4 @ u =
      f @ x1 @ (M2 @ x1 @ (M1 @ x1 @ u @ x3) @ (M2 @ u @ x3 @ x4))).
    { intros. unfold B3, P3_1, P3_2, cM1, cM2, w, a1, a3, a4. rewrite cabs_correct. simpl. reflexivity. }

    assert (HB4 : forall x1 x2 x3 x4 u,
      B4 x1 x2 x3 x4 @ u =
      f @ x1 @ (M3 @ x1 @ (M3 @ x3 @ x4 @ x4) @ (M3 @ x3 @ x4 @ u))).
    { intros. unfold B4, P4_1, P4_2, cM3, w, a1, a3, a4. rewrite cabs_correct. simpl. reflexivity. }

    assert (EA1 : A1 = Y @ B1 A1 A2 A3 A4) by (transitivity (H1 @ A1 @ A2 @ A3 @ A4); [exact HA1 | apply HH1]).
    assert (EA2 : A2 = Y @ B2 A1 A2 A3 A4) by (transitivity (H2 @ A1 @ A2 @ A3 @ A4); [exact HA2 | apply HH2]).
    assert (EA3 : A3 = Y @ B3 A1 A2 A3 A4) by (transitivity (H3 @ A1 @ A2 @ A3 @ A4); [exact HA3 | apply HH3]).
    assert (EA4 : A4 = Y @ B4 A1 A2 A3 A4) by (transitivity (H4 @ A1 @ A2 @ A3 @ A4); [exact HA4 | apply HH4]).

    (* Step 1: A1 = A2 by unfolding + H3_step1 *)
    assert (HA12 : A1 = A2).
    {
      assert (U1 : A1 = B1 A1 A2 A3 A4 @ A1).
      { transitivity (Y @ B1 A1 A2 A3 A4); [exact EA1 | rewrite Y_law at 1; f_equal; symmetry; exact EA1]. }
      assert (U2 : A2 = B2 A1 A2 A3 A4 @ A2).
      { transitivity (Y @ B2 A1 A2 A3 A4); [exact EA2 | rewrite Y_law at 1; f_equal; symmetry; exact EA2]. }
      transitivity (B1 A1 A2 A3 A4 @ A1); [exact U1 |].
      symmetry.
      transitivity (B2 A1 A2 A3 A4 @ A2); [exact U2 |].
      rewrite HB1, HB2.
      rewrite !H3_step1.
      reflexivity.
    }

    (* Step 2: A3 = A4 by unfolding + H3_head + H3_step2 *)
    assert (HA34 : A3 = A4).
    {
      assert (U3 : A3 = B3 A1 A2 A3 A4 @ A3).
      { transitivity (Y @ B3 A1 A2 A3 A4); [exact EA3 | rewrite Y_law at 1; f_equal; symmetry; exact EA3]. }
      assert (U4 : A4 = B4 A1 A2 A3 A4 @ A4).
      { transitivity (Y @ B4 A1 A2 A3 A4); [exact EA4 | rewrite Y_law at 1; f_equal; symmetry; exact EA4]. }
      transitivity (B3 A1 A2 A3 A4 @ A3); [exact U3 |].
      symmetry.
      transitivity (B4 A1 A2 A3 A4 @ A4); [exact U4 |].
      rewrite HB3, HB4.
      rewrite H3_head, !H3_step2.
      reflexivity.
    }

    (* Step 3: A2 = A3 by Y_ext after A2 = A1 and A4 = A3 (Slot 2 is literally identical!) *)
    assert (EA2' : A2 = Y @ B2 A1 A1 A3 A3).
    { transitivity (Y @ B2 A1 A2 A3 A4); [exact EA2 | rewrite <- HA12, <- HA34; reflexivity]. }
    assert (EA3' : A3 = Y @ B3 A1 A1 A3 A3).
    { transitivity (Y @ B3 A1 A2 A3 A4); [exact EA3 | rewrite <- HA12, <- HA34; reflexivity]. }

    assert (HA23 : A2 = A3).
    {
      transitivity (Y @ B2 A1 A1 A3 A3); [exact EA2' |].
      symmetry.
      transitivity (Y @ B3 A1 A1 A3 A3); [exact EA3' |].
      symmetry.
      apply Y_ext. intro u.
      rewrite HB2, HB3, M2_idem.
      reflexivity.
    }

    assert (H14 : A1 = A4) by (rewrite HA12, HA23, HA34; reflexivity).
    assert (H13 : A1 = A3) by (rewrite HA12, HA23; reflexivity).

    assert (EA1' : A1 = Y @ B1 A1 A1 A1 A1).
    { transitivity (Y @ B1 A1 A2 A3 A4); [exact EA1 | rewrite <- HA12, <- H13, <- H14; reflexivity]. }
    assert (EA4' : A4 = Y @ B4 A1 A1 A1 A1).
    { transitivity (Y @ B4 A1 A2 A3 A4); [exact EA4 | rewrite <- HA12, <- H13, <- H14; reflexivity]. }

    (* Step 4: diag f = A1 *)
    assert (Hleft : diag f = A1).
    {
      symmetry.
      transitivity (Y @ B1 A1 A1 A1 A1); [exact EA1' |].
      symmetry.
      unfold diag.
      apply Y_ext. intro u.
      unfold compile1. rewrite cabs_correct. simpl.
      rewrite HB1, M2_idem, !H3_head.
      reflexivity.
    }

    (* Step 5: A4 = rfd f A1 *)
    assert (Hright : A4 = rfd f A1).
    {
      transitivity (Y @ B4 A1 A1 A1 A1); [exact EA4' |].
      unfold rfd.
      apply Y_ext. intro u.
      unfold compile1. rewrite cabs_correct. simpl.
      rewrite HB4, !H3_last.
      reflexivity.
    }

    transitivity A1; [exact Hleft |].
    transitivity A4; [exact H14 | rewrite Hleft; exact Hright].
  Qed.

  (* ======================================================================== *)
  (* Theorem 2: Order-3 Hagemann-Mitschke (4-Permutability) is Inconsistent   *)
  (* ======================================================================== *)
  Theorem hm3_inconsistent : forall x y : U, x = y.
  Proof.
    assert (Hall : forall x, x = Y @ I0).
    {
      intro x.
      assert (Hx1 : x = diag (M1 @ x)).
      {
        transitivity (Y @ (K @ x)); [symmetry; apply Y_const |].
        unfold diag. apply Y_ext. intro u.
        unfold compile1. rewrite cabs_correct. simpl.
        rewrite K_law, H3_head. reflexivity.
      }
      assert (Hx2 : x = diag (M2 @ x)).
      {
        transitivity (diag (M1 @ x)); [exact Hx1 |].
        transitivity (rfd (M1 @ x) (diag (M1 @ x))); [apply hm3_rfd |].
        rewrite <- Hx1.
        unfold rfd, diag. apply Y_ext. intro u.
        unfold compile1. rewrite !cabs_correct. simpl.
        apply H3_step1.
      }
      assert (Hx3 : x = diag (M3 @ x)).
      {
        transitivity (diag (M2 @ x)); [exact Hx2 |].
        transitivity (rfd (M2 @ x) (diag (M2 @ x))); [apply hm3_rfd |].
        rewrite <- Hx2.
        unfold rfd, diag. apply Y_ext. intro u.
        unfold compile1. rewrite !cabs_correct. simpl.
        apply H3_step2.
      }
      transitivity (diag (M3 @ x)); [exact Hx3 |].
      transitivity (rfd (M3 @ x) (diag (M3 @ x))); [apply hm3_rfd |].
      rewrite <- Hx3.
      unfold rfd. apply Y_ext. intro u.
      unfold compile1. rewrite cabs_correct. simpl.
      rewrite H3_last, I0_law. reflexivity.
    }
    intros x y. rewrite (Hall x), (Hall y). reflexivity.
  Qed.

End HM3_Inconsistency.

Print Assumptions hm3_inconsistent.
