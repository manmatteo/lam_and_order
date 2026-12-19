(* ========================================================================== *)
(* Sound, Axiom-Free Inconsistency of the Order-4 Hagemann-Mitschke Chain     *)
(* (5-Permutability / T_5) in Untyped Lambda-Beta Theories                    *)
(*                                                                            *)
(* Standalone 8-component balanced ((UEU)E(UEU)) hybrid Bekic witness,        *)
(* constructed by applying the doubling step to hm4_phi3_in_D (HM4_Ladder.v)  *)
(* and its mirror:                                                            *)
(*   - Left half (A1..A4):  hm4_phi3_in_D composed with sigma(x)=M2(x,a8,a8), *)
(*                          head slot replaced by M1(w,a1,a8)                 *)
(*   - Right half (A5..A8): mirror(hm4_phi3_in_D) wrapped in M4(sigma(a1),Y,R)*)
(*   - Center E45 bridge:   M4(M2(a1,a5,a5), M2(w,a5,a5), M2(w,a5,a5))        *)
(*                                                                            *)
(* See theories/Inconsistency_AllN.v for the general proof for ALL n >= 1.    *)
(*                                                                            *)
(* Verified with Rocq 9.1.1:                                                  *)
(*   Print Assumptions hm4_inconsistent -> Closed under the global context.   *)
(* ========================================================================== *)

Require Import Setoid.
Fixpoint eqb_nat (n m : nat) : bool :=
  match n, m with
  | O, O => true
  | S n1, S m1 => eqb_nat n1 m1
  | _, _ => false
  end.

Section HM4_Inconsistency.
  Context {U : Type}.
  Variable app : U -> U -> U.
  Variables S K Y : U.
  Local Infix "@" := app (at level 40, left associativity).
  Hypothesis K_law : forall x y, K @ x @ y = x.
  Hypothesis S_law : forall x y z, S @ x @ y @ z = (x @ z) @ (y @ z).
  Hypothesis Y_law : forall f, Y @ f = f @ (Y @ f).
  Hypothesis Y_ext : forall f g, (forall x, f @ x = g @ x) -> Y @ f = Y @ g.
  Definition I0 : U := S @ K @ K.
  Lemma I0_law : forall x, I0 @ x = x.
  Proof. intro x. unfold I0. rewrite S_law, K_law. reflexivity. Qed.
  Lemma Y_const : forall c, Y @ (K @ c) = c.
  Proof. intro c. rewrite Y_law at 1. apply K_law. Qed.
  Inductive cexpr : Type := CVar : nat -> cexpr | CConst : U -> cexpr | CApp : cexpr -> cexpr -> cexpr.
  Fixpoint ceval (env : nat -> U) (e : cexpr) : U :=
    match e with CVar n => env n | CConst c => c | CApp e1 e2 => ceval env e1 @ ceval env e2 end.
  Fixpoint cabs (x : nat) (e : cexpr) : cexpr :=
    match e with
    | CVar y => if eqb_nat x y then CConst I0 else CApp (CConst K) (CVar y)
    | CConst c => CApp (CConst K) (CConst c)
    | CApp e1 e2 => CApp (CApp (CConst S) (cabs x e1)) (cabs x e2)
    end.
  Lemma cabs_correct : forall x e env v,
    ceval env (cabs x e) @ v = ceval (fun y => if eqb_nat x y then v else env y) e.
  Proof.
    intros x e. induction e as [y | c | e1 IHe1 e2 IHe2]; intros env v; simpl.
    - destruct (eqb_nat x y); [apply I0_law | apply K_law].
    - apply K_law.
    - rewrite S_law, IHe1, IHe2. reflexivity.
  Qed.
  Definition env0 : nat -> U := fun _ => I0.
  Definition compile1 (x1 : nat) (e : cexpr) : U := ceval env0 (cabs x1 e).
  Definition compile2 (x1 x2 : nat) (e : cexpr) : U := ceval env0 (cabs x1 (cabs x2 e)).
  Definition compileK (e : cexpr) : U := ceval env0 (cabs 1 (cabs 2 (cabs 3 (cabs 4 (cabs 5 (cabs 6 (cabs 7 (cabs 8 e)))))))).
  Theorem mutual_fixpoint : forall H1 H2 H3 H4 H5 H6 H7 H8 : U, exists A1 A2 A3 A4 A5 A6 A7 A8 : U,
    A1 = H1 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8 /\ A2 = H2 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8 /\ A3 = H3 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8 /\ A4 = H4 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8 /\ A5 = H5 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8 /\ A6 = H6 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8 /\ A7 = H7 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8 /\ A8 = H8 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8.
  Proof.
    intros H1 H2 H3 H4 H5 H6 H7 H8.
    set (pi1 := compileK (CVar 1)).
    assert (Hpi1 : forall x1 x2 x3 x4 x5 x6 x7 x8, pi1 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = x1).
    { intros. unfold pi1, compileK. rewrite !cabs_correct. simpl. reflexivity. }
    set (pi2 := compileK (CVar 2)).
    assert (Hpi2 : forall x1 x2 x3 x4 x5 x6 x7 x8, pi2 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = x2).
    { intros. unfold pi2, compileK. rewrite !cabs_correct. simpl. reflexivity. }
    set (pi3 := compileK (CVar 3)).
    assert (Hpi3 : forall x1 x2 x3 x4 x5 x6 x7 x8, pi3 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = x3).
    { intros. unfold pi3, compileK. rewrite !cabs_correct. simpl. reflexivity. }
    set (pi4 := compileK (CVar 4)).
    assert (Hpi4 : forall x1 x2 x3 x4 x5 x6 x7 x8, pi4 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = x4).
    { intros. unfold pi4, compileK. rewrite !cabs_correct. simpl. reflexivity. }
    set (pi5 := compileK (CVar 5)).
    assert (Hpi5 : forall x1 x2 x3 x4 x5 x6 x7 x8, pi5 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = x5).
    { intros. unfold pi5, compileK. rewrite !cabs_correct. simpl. reflexivity. }
    set (pi6 := compileK (CVar 6)).
    assert (Hpi6 : forall x1 x2 x3 x4 x5 x6 x7 x8, pi6 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = x6).
    { intros. unfold pi6, compileK. rewrite !cabs_correct. simpl. reflexivity. }
    set (pi7 := compileK (CVar 7)).
    assert (Hpi7 : forall x1 x2 x3 x4 x5 x6 x7 x8, pi7 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = x7).
    { intros. unfold pi7, compileK. rewrite !cabs_correct. simpl. reflexivity. }
    set (pi8 := compileK (CVar 8)).
    assert (Hpi8 : forall x1 x2 x3 x4 x5 x6 x7 x8, pi8 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = x8).
    { intros. unfold pi8, compileK. rewrite !cabs_correct. simpl. reflexivity. }
    set (apK := fun H => CApp (CApp (CApp (CApp (CApp (CApp (CApp (CApp (CConst H) (CApp (CVar 0) (CConst pi1))) (CApp (CVar 0) (CConst pi2))) (CApp (CVar 0) (CConst pi3))) (CApp (CVar 0) (CConst pi4))) (CApp (CVar 0) (CConst pi5))) (CApp (CVar 0) (CConst pi6))) (CApp (CVar 0) (CConst pi7))) (CApp (CVar 0) (CConst pi8))).
    set (step_tuple := compile2 0 1 (CApp (CApp (CApp (CApp (CApp (CApp (CApp (CApp (CVar 1) (apK H1)) (apK H2)) (apK H3)) (apK H4)) (apK H5)) (apK H6)) (apK H7)) (apK H8))).
    set (T := Y @ step_tuple).
    exists (T @ pi1), (T @ pi2), (T @ pi3), (T @ pi4), (T @ pi5), (T @ pi6), (T @ pi7), (T @ pi8).
    assert (HT : forall sel, T @ sel = sel @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H5 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H6 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H7 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H8 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8))).
    { intro sel. unfold T at 1. rewrite Y_law at 1. unfold step_tuple, apK, compile2.
      rewrite !cabs_correct. simpl. reflexivity. }
    repeat split.
    - transitivity (pi1 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H5 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H6 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H7 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H8 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8))); [apply HT | apply Hpi1].
    - transitivity (pi2 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H5 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H6 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H7 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H8 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8))); [apply HT | apply Hpi2].
    - transitivity (pi3 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H5 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H6 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H7 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H8 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8))); [apply HT | apply Hpi3].
    - transitivity (pi4 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H5 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H6 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H7 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H8 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8))); [apply HT | apply Hpi4].
    - transitivity (pi5 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H5 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H6 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H7 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H8 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8))); [apply HT | apply Hpi5].
    - transitivity (pi6 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H5 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H6 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H7 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H8 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8))); [apply HT | apply Hpi6].
    - transitivity (pi7 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H5 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H6 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H7 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H8 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8))); [apply HT | apply Hpi7].
    - transitivity (pi8 @ (H1 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H2 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H3 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H4 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H5 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H6 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H7 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8)) @ (H8 @ (T @ pi1) @ (T @ pi2) @ (T @ pi3) @ (T @ pi4) @ (T @ pi5) @ (T @ pi6) @ (T @ pi7) @ (T @ pi8))); [apply HT | apply Hpi8].
  Qed.
  Variables M1 M2 M3 M4 : U.
  Hypothesis H_head : forall x y, M1 @ x @ y @ y = x.
  Hypothesis H_step1 : forall x y, M1 @ x @ x @ y = M2 @ x @ y @ y.
  Hypothesis H_step2 : forall x y, M2 @ x @ x @ y = M3 @ x @ y @ y.
  Hypothesis H_step3 : forall x y, M3 @ x @ x @ y = M4 @ x @ y @ y.
  Hypothesis H_last : forall x y, M4 @ x @ x @ y = y.
  Ltac hm_norm := repeat first [ rewrite H_head | rewrite H_step1 | rewrite H_step2 | rewrite H_step3 | rewrite H_last ].
  Definition cM1 (a b c : cexpr) : cexpr := CApp (CApp (CApp (CConst M1) a) b) c.
  Definition cM2 (a b c : cexpr) : cexpr := CApp (CApp (CApp (CConst M2) a) b) c.
  Definition cM3 (a b c : cexpr) : cexpr := CApp (CApp (CApp (CConst M3) a) b) c.
  Definition cM4 (a b c : cexpr) : cexpr := CApp (CApp (CApp (CConst M4) a) b) c.
  Definition diag (f : U) : U := Y @ compile1 0 (CApp (CApp (CConst f) (CVar 0)) (CVar 0)).
  Definition rfd (f a : U) : U := Y @ compile1 0 (CApp (CApp (CConst f) (CConst a)) (CVar 0)).

  Theorem rfd_holds : forall f : U, diag f = rfd f (diag f).
  Proof.
    intro f.
    set (w := CVar 0).
    set (a1 := CVar 1).
    set (a2 := CVar 2).
    set (a3 := CVar 3).
    set (a4 := CVar 4).
    set (a5 := CVar 5).
    set (a6 := CVar 6).
    set (a7 := CVar 7).
    set (a8 := CVar 8).
    set (P1_1 := (cM1 w a1 a2)).
    set (P1_2 := (cM1 (cM1 w a1 a8) (cM2 a1 a8 a8) (cM3 (cM2 a2 a8 a8) (cM2 a3 a8 a8) (cM2 a3 a8 a8)))).
    set (P2_1 := (cM2 a1 a2 a2)).
    set (P2_2 := (cM2 (cM1 (cM2 a1 a8 a8) (cM2 a2 a8 a8) (cM2 w a8 a8)) (cM2 (cM2 a2 a8 a8) (cM2 w a8 a8) (cM2 a3 a8 a8)) (cM3 (cM2 w a8 a8) (cM2 a3 a8 a8) (cM2 a3 a8 a8)))).
    set (P3_1 := a1).
    set (P3_2 := (cM2 (cM2 (cM2 a1 a8 a8) (cM2 w a8 a8) (cM2 w a8 a8)) (cM2 (cM2 a1 a8 a8) (cM2 w a8 a8) (cM2 a3 a8 a8)) (cM3 (cM2 w a8 a8) (cM2 a3 a8 a8) (cM2 a4 a8 a8)))).
    set (P4_1 := a1).
    set (P4_2 := (cM3 (cM2 (cM2 a1 a8 a8) (cM2 a3 a8 a8) (cM2 a3 a8 a8)) (cM4 (cM2 a3 a8 a8) (cM2 a4 a8 a8) (cM2 a4 a8 a8)) (cM4 (cM2 a3 a8 a8) (cM2 a4 a8 a8) (cM2 w a8 a8)))).
    set (P5_1 := a1).
    set (P5_2 := (cM4 (cM2 a1 a8 a8) (cM2 w a5 a6) (cM2 (cM1 w a5 a6) (cM1 a5 a5 a6) (cM3 a6 a6 a8)))).
    set (P6_1 := a1).
    set (P6_2 := (cM4 (cM2 a1 a8 a8) (cM3 a5 a6 a6) (cM3 (cM2 a5 a6 w) (cM3 a6 w a8) (cM3 w w a8)))).
    set (P7_1 := a1).
    set (P7_2 := (cM4 (cM2 a1 a8 a8) a5 (cM3 (cM2 a6 a6 w) (cM3 a6 w a7) (cM4 w a7 a8)))).
    set (P8_1 := a1).
    set (P8_2 := (cM4 (cM2 a1 a8 a8) a5 (cM4 (cM2 a6 a6 a7) a8 w))).
    set (mkH := fun p1 p2 => compileK (CApp (CConst Y) (cabs 0 (CApp (CApp (CConst f) p1) p2)))).
    set (H1 := mkH P1_1 P1_2).
    set (H2 := mkH P2_1 P2_2).
    set (H3 := mkH P3_1 P3_2).
    set (H4 := mkH P4_1 P4_2).
    set (H5 := mkH P5_1 P5_2).
    set (H6 := mkH P6_1 P6_2).
    set (H7 := mkH P7_1 P7_2).
    set (H8 := mkH P8_1 P8_2).
    destruct (mutual_fixpoint H1 H2 H3 H4 H5 H6 H7 H8) as [A1 [A2 [A3 [A4 [A5 [A6 [A7 [A8 [HA1 [HA2 [HA3 [HA4 [HA5 [HA6 [HA7 HA8]]]]]]]]]]]]]]].
    set (B1 := fun x1 x2 x3 x4 x5 x6 x7 x8 => ceval (fun y => if eqb_nat 8 y then x8 else if eqb_nat 7 y then x7 else if eqb_nat 6 y then x6 else if eqb_nat 5 y then x5 else if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y) (cabs 0 (CApp (CApp (CConst f) P1_1) P1_2))).
    assert (HH1 : forall x1 x2 x3 x4 x5 x6 x7 x8, H1 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = Y @ B1 x1 x2 x3 x4 x5 x6 x7 x8).
    { intros. unfold H1, mkH, compileK. rewrite !cabs_correct. reflexivity. }
    assert (HB1 : forall x1 x2 x3 x4 x5 x6 x7 x8 u, B1 x1 x2 x3 x4 x5 x6 x7 x8 @ u = f @ (M1 @ u @ x1 @ x2) @ (M1 @ (M1 @ u @ x1 @ x8) @ (M2 @ x1 @ x8 @ x8) @ (M3 @ (M2 @ x2 @ x8 @ x8) @ (M2 @ x3 @ x8 @ x8) @ (M2 @ x3 @ x8 @ x8)))).
    { intros. unfold B1, P1_1, P1_2, cM1, cM2, cM3, cM4, w, a1, a2, a3, a4, a5, a6, a7, a8. rewrite cabs_correct. simpl. reflexivity. }
    assert (EA1 : A1 = Y @ B1 A1 A2 A3 A4 A5 A6 A7 A8) by (transitivity (H1 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8); [exact HA1 | apply HH1]).
    assert (UA1 : A1 = B1 A1 A2 A3 A4 A5 A6 A7 A8 @ A1).
    { transitivity (Y @ B1 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA1 | rewrite Y_law at 1; f_equal; symmetry; exact EA1]. }
    set (B2 := fun x1 x2 x3 x4 x5 x6 x7 x8 => ceval (fun y => if eqb_nat 8 y then x8 else if eqb_nat 7 y then x7 else if eqb_nat 6 y then x6 else if eqb_nat 5 y then x5 else if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y) (cabs 0 (CApp (CApp (CConst f) P2_1) P2_2))).
    assert (HH2 : forall x1 x2 x3 x4 x5 x6 x7 x8, H2 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = Y @ B2 x1 x2 x3 x4 x5 x6 x7 x8).
    { intros. unfold H2, mkH, compileK. rewrite !cabs_correct. reflexivity. }
    assert (HB2 : forall x1 x2 x3 x4 x5 x6 x7 x8 u, B2 x1 x2 x3 x4 x5 x6 x7 x8 @ u = f @ (M2 @ x1 @ x2 @ x2) @ (M2 @ (M1 @ (M2 @ x1 @ x8 @ x8) @ (M2 @ x2 @ x8 @ x8) @ (M2 @ u @ x8 @ x8)) @ (M2 @ (M2 @ x2 @ x8 @ x8) @ (M2 @ u @ x8 @ x8) @ (M2 @ x3 @ x8 @ x8)) @ (M3 @ (M2 @ u @ x8 @ x8) @ (M2 @ x3 @ x8 @ x8) @ (M2 @ x3 @ x8 @ x8)))).
    { intros. unfold B2, P2_1, P2_2, cM1, cM2, cM3, cM4, w, a1, a2, a3, a4, a5, a6, a7, a8. rewrite cabs_correct. simpl. reflexivity. }
    assert (EA2 : A2 = Y @ B2 A1 A2 A3 A4 A5 A6 A7 A8) by (transitivity (H2 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8); [exact HA2 | apply HH2]).
    assert (UA2 : A2 = B2 A1 A2 A3 A4 A5 A6 A7 A8 @ A2).
    { transitivity (Y @ B2 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA2 | rewrite Y_law at 1; f_equal; symmetry; exact EA2]. }
    set (B3 := fun x1 x2 x3 x4 x5 x6 x7 x8 => ceval (fun y => if eqb_nat 8 y then x8 else if eqb_nat 7 y then x7 else if eqb_nat 6 y then x6 else if eqb_nat 5 y then x5 else if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y) (cabs 0 (CApp (CApp (CConst f) P3_1) P3_2))).
    assert (HH3 : forall x1 x2 x3 x4 x5 x6 x7 x8, H3 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = Y @ B3 x1 x2 x3 x4 x5 x6 x7 x8).
    { intros. unfold H3, mkH, compileK. rewrite !cabs_correct. reflexivity. }
    assert (HB3 : forall x1 x2 x3 x4 x5 x6 x7 x8 u, B3 x1 x2 x3 x4 x5 x6 x7 x8 @ u = f @ x1 @ (M2 @ (M2 @ (M2 @ x1 @ x8 @ x8) @ (M2 @ u @ x8 @ x8) @ (M2 @ u @ x8 @ x8)) @ (M2 @ (M2 @ x1 @ x8 @ x8) @ (M2 @ u @ x8 @ x8) @ (M2 @ x3 @ x8 @ x8)) @ (M3 @ (M2 @ u @ x8 @ x8) @ (M2 @ x3 @ x8 @ x8) @ (M2 @ x4 @ x8 @ x8)))).
    { intros. unfold B3, P3_1, P3_2, cM1, cM2, cM3, cM4, w, a1, a2, a3, a4, a5, a6, a7, a8. rewrite cabs_correct. simpl. reflexivity. }
    assert (EA3 : A3 = Y @ B3 A1 A2 A3 A4 A5 A6 A7 A8) by (transitivity (H3 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8); [exact HA3 | apply HH3]).
    assert (UA3 : A3 = B3 A1 A2 A3 A4 A5 A6 A7 A8 @ A3).
    { transitivity (Y @ B3 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA3 | rewrite Y_law at 1; f_equal; symmetry; exact EA3]. }
    set (B4 := fun x1 x2 x3 x4 x5 x6 x7 x8 => ceval (fun y => if eqb_nat 8 y then x8 else if eqb_nat 7 y then x7 else if eqb_nat 6 y then x6 else if eqb_nat 5 y then x5 else if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y) (cabs 0 (CApp (CApp (CConst f) P4_1) P4_2))).
    assert (HH4 : forall x1 x2 x3 x4 x5 x6 x7 x8, H4 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = Y @ B4 x1 x2 x3 x4 x5 x6 x7 x8).
    { intros. unfold H4, mkH, compileK. rewrite !cabs_correct. reflexivity. }
    assert (HB4 : forall x1 x2 x3 x4 x5 x6 x7 x8 u, B4 x1 x2 x3 x4 x5 x6 x7 x8 @ u = f @ x1 @ (M3 @ (M2 @ (M2 @ x1 @ x8 @ x8) @ (M2 @ x3 @ x8 @ x8) @ (M2 @ x3 @ x8 @ x8)) @ (M4 @ (M2 @ x3 @ x8 @ x8) @ (M2 @ x4 @ x8 @ x8) @ (M2 @ x4 @ x8 @ x8)) @ (M4 @ (M2 @ x3 @ x8 @ x8) @ (M2 @ x4 @ x8 @ x8) @ (M2 @ u @ x8 @ x8)))).
    { intros. unfold B4, P4_1, P4_2, cM1, cM2, cM3, cM4, w, a1, a2, a3, a4, a5, a6, a7, a8. rewrite cabs_correct. simpl. reflexivity. }
    assert (EA4 : A4 = Y @ B4 A1 A2 A3 A4 A5 A6 A7 A8) by (transitivity (H4 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8); [exact HA4 | apply HH4]).
    assert (UA4 : A4 = B4 A1 A2 A3 A4 A5 A6 A7 A8 @ A4).
    { transitivity (Y @ B4 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA4 | rewrite Y_law at 1; f_equal; symmetry; exact EA4]. }
    set (B5 := fun x1 x2 x3 x4 x5 x6 x7 x8 => ceval (fun y => if eqb_nat 8 y then x8 else if eqb_nat 7 y then x7 else if eqb_nat 6 y then x6 else if eqb_nat 5 y then x5 else if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y) (cabs 0 (CApp (CApp (CConst f) P5_1) P5_2))).
    assert (HH5 : forall x1 x2 x3 x4 x5 x6 x7 x8, H5 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = Y @ B5 x1 x2 x3 x4 x5 x6 x7 x8).
    { intros. unfold H5, mkH, compileK. rewrite !cabs_correct. reflexivity. }
    assert (HB5 : forall x1 x2 x3 x4 x5 x6 x7 x8 u, B5 x1 x2 x3 x4 x5 x6 x7 x8 @ u = f @ x1 @ (M4 @ (M2 @ x1 @ x8 @ x8) @ (M2 @ u @ x5 @ x6) @ (M2 @ (M1 @ u @ x5 @ x6) @ (M1 @ x5 @ x5 @ x6) @ (M3 @ x6 @ x6 @ x8)))).
    { intros. unfold B5, P5_1, P5_2, cM1, cM2, cM3, cM4, w, a1, a2, a3, a4, a5, a6, a7, a8. rewrite cabs_correct. simpl. reflexivity. }
    assert (EA5 : A5 = Y @ B5 A1 A2 A3 A4 A5 A6 A7 A8) by (transitivity (H5 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8); [exact HA5 | apply HH5]).
    assert (UA5 : A5 = B5 A1 A2 A3 A4 A5 A6 A7 A8 @ A5).
    { transitivity (Y @ B5 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA5 | rewrite Y_law at 1; f_equal; symmetry; exact EA5]. }
    set (B6 := fun x1 x2 x3 x4 x5 x6 x7 x8 => ceval (fun y => if eqb_nat 8 y then x8 else if eqb_nat 7 y then x7 else if eqb_nat 6 y then x6 else if eqb_nat 5 y then x5 else if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y) (cabs 0 (CApp (CApp (CConst f) P6_1) P6_2))).
    assert (HH6 : forall x1 x2 x3 x4 x5 x6 x7 x8, H6 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = Y @ B6 x1 x2 x3 x4 x5 x6 x7 x8).
    { intros. unfold H6, mkH, compileK. rewrite !cabs_correct. reflexivity. }
    assert (HB6 : forall x1 x2 x3 x4 x5 x6 x7 x8 u, B6 x1 x2 x3 x4 x5 x6 x7 x8 @ u = f @ x1 @ (M4 @ (M2 @ x1 @ x8 @ x8) @ (M3 @ x5 @ x6 @ x6) @ (M3 @ (M2 @ x5 @ x6 @ u) @ (M3 @ x6 @ u @ x8) @ (M3 @ u @ u @ x8)))).
    { intros. unfold B6, P6_1, P6_2, cM1, cM2, cM3, cM4, w, a1, a2, a3, a4, a5, a6, a7, a8. rewrite cabs_correct. simpl. reflexivity. }
    assert (EA6 : A6 = Y @ B6 A1 A2 A3 A4 A5 A6 A7 A8) by (transitivity (H6 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8); [exact HA6 | apply HH6]).
    assert (UA6 : A6 = B6 A1 A2 A3 A4 A5 A6 A7 A8 @ A6).
    { transitivity (Y @ B6 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA6 | rewrite Y_law at 1; f_equal; symmetry; exact EA6]. }
    set (B7 := fun x1 x2 x3 x4 x5 x6 x7 x8 => ceval (fun y => if eqb_nat 8 y then x8 else if eqb_nat 7 y then x7 else if eqb_nat 6 y then x6 else if eqb_nat 5 y then x5 else if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y) (cabs 0 (CApp (CApp (CConst f) P7_1) P7_2))).
    assert (HH7 : forall x1 x2 x3 x4 x5 x6 x7 x8, H7 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = Y @ B7 x1 x2 x3 x4 x5 x6 x7 x8).
    { intros. unfold H7, mkH, compileK. rewrite !cabs_correct. reflexivity. }
    assert (HB7 : forall x1 x2 x3 x4 x5 x6 x7 x8 u, B7 x1 x2 x3 x4 x5 x6 x7 x8 @ u = f @ x1 @ (M4 @ (M2 @ x1 @ x8 @ x8) @ x5 @ (M3 @ (M2 @ x6 @ x6 @ u) @ (M3 @ x6 @ u @ x7) @ (M4 @ u @ x7 @ x8)))).
    { intros. unfold B7, P7_1, P7_2, cM1, cM2, cM3, cM4, w, a1, a2, a3, a4, a5, a6, a7, a8. rewrite cabs_correct. simpl. reflexivity. }
    assert (EA7 : A7 = Y @ B7 A1 A2 A3 A4 A5 A6 A7 A8) by (transitivity (H7 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8); [exact HA7 | apply HH7]).
    assert (UA7 : A7 = B7 A1 A2 A3 A4 A5 A6 A7 A8 @ A7).
    { transitivity (Y @ B7 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA7 | rewrite Y_law at 1; f_equal; symmetry; exact EA7]. }
    set (B8 := fun x1 x2 x3 x4 x5 x6 x7 x8 => ceval (fun y => if eqb_nat 8 y then x8 else if eqb_nat 7 y then x7 else if eqb_nat 6 y then x6 else if eqb_nat 5 y then x5 else if eqb_nat 4 y then x4 else if eqb_nat 3 y then x3 else if eqb_nat 2 y then x2 else if eqb_nat 1 y then x1 else env0 y) (cabs 0 (CApp (CApp (CConst f) P8_1) P8_2))).
    assert (HH8 : forall x1 x2 x3 x4 x5 x6 x7 x8, H8 @ x1 @ x2 @ x3 @ x4 @ x5 @ x6 @ x7 @ x8 = Y @ B8 x1 x2 x3 x4 x5 x6 x7 x8).
    { intros. unfold H8, mkH, compileK. rewrite !cabs_correct. reflexivity. }
    assert (HB8 : forall x1 x2 x3 x4 x5 x6 x7 x8 u, B8 x1 x2 x3 x4 x5 x6 x7 x8 @ u = f @ x1 @ (M4 @ (M2 @ x1 @ x8 @ x8) @ x5 @ (M4 @ (M2 @ x6 @ x6 @ x7) @ x8 @ u))).
    { intros. unfold B8, P8_1, P8_2, cM1, cM2, cM3, cM4, w, a1, a2, a3, a4, a5, a6, a7, a8. rewrite cabs_correct. simpl. reflexivity. }
    assert (EA8 : A8 = Y @ B8 A1 A2 A3 A4 A5 A6 A7 A8) by (transitivity (H8 @ A1 @ A2 @ A3 @ A4 @ A5 @ A6 @ A7 @ A8); [exact HA8 | apply HH8]).
    assert (UA8 : A8 = B8 A1 A2 A3 A4 A5 A6 A7 A8 @ A8).
    { transitivity (Y @ B8 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA8 | rewrite Y_law at 1; f_equal; symmetry; exact EA8]. }
    assert (L1_2 : A1 = A2).
    { transitivity (B1 A1 A2 A3 A4 A5 A6 A7 A8 @ A1); [exact UA1 |]. symmetry.
      transitivity (B2 A1 A2 A3 A4 A5 A6 A7 A8 @ A2); [exact UA2 |].
      rewrite HB1, HB2. hm_norm. reflexivity. }
    assert (R_2_new : A1 = A2) by congruence.
    try clear R_2. rename R_2_new into R_2.
    assert (L3_4 : A3 = A4).
    { transitivity (B3 A1 A2 A3 A4 A5 A6 A7 A8 @ A3); [exact UA3 |]. symmetry.
      transitivity (B4 A1 A2 A3 A4 A5 A6 A7 A8 @ A4); [exact UA4 |].
      rewrite HB3, HB4. rewrite <- ?R_2. hm_norm. reflexivity. }
    assert (R_2_new : A1 = A2) by congruence.
    assert (R_4_new : A3 = A4) by congruence.
    try clear R_2. rename R_2_new into R_2.
    try clear R_4. rename R_4_new into R_4.
    assert (L5_6 : A5 = A6).
    { transitivity (B5 A1 A2 A3 A4 A5 A6 A7 A8 @ A5); [exact UA5 |]. symmetry.
      transitivity (B6 A1 A2 A3 A4 A5 A6 A7 A8 @ A6); [exact UA6 |].
      rewrite HB5, HB6. rewrite <- ?R_2, <- ?R_4. hm_norm. reflexivity. }
    assert (R_2_new : A1 = A2) by congruence.
    assert (R_4_new : A3 = A4) by congruence.
    assert (R_6_new : A5 = A6) by congruence.
    try clear R_2. rename R_2_new into R_2.
    try clear R_4. rename R_4_new into R_4.
    try clear R_6. rename R_6_new into R_6.
    assert (L7_8 : A7 = A8).
    { transitivity (B7 A1 A2 A3 A4 A5 A6 A7 A8 @ A7); [exact UA7 |]. symmetry.
      transitivity (B8 A1 A2 A3 A4 A5 A6 A7 A8 @ A8); [exact UA8 |].
      rewrite HB7, HB8. rewrite <- ?R_2, <- ?R_4, <- ?R_6. hm_norm. reflexivity. }
    assert (R_2_new : A1 = A2) by congruence.
    assert (R_4_new : A3 = A4) by congruence.
    assert (R_6_new : A5 = A6) by congruence.
    assert (R_8_new : A7 = A8) by congruence.
    try clear R_2. rename R_2_new into R_2.
    try clear R_4. rename R_4_new into R_4.
    try clear R_6. rename R_6_new into R_6.
    try clear R_8. rename R_8_new into R_8.
    assert (L2_3 : A2 = A3).
    { transitivity (Y @ B2 A1 A1 A3 A3 A5 A5 A7 A7); [transitivity (Y @ B2 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA2 | rewrite <- ?R_2, <- ?R_4, <- ?R_6, <- ?R_8; reflexivity] |].
      symmetry. transitivity (Y @ B3 A1 A1 A3 A3 A5 A5 A7 A7); [transitivity (Y @ B3 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA3 | rewrite <- ?R_2, <- ?R_4, <- ?R_6, <- ?R_8; reflexivity] |].
      symmetry. apply Y_ext. intro u. rewrite HB2, HB3. hm_norm. reflexivity. }
    assert (R_2_new : A1 = A2) by congruence.
    assert (R_3_new : A1 = A3) by congruence.
    assert (R_4_new : A1 = A4) by congruence.
    assert (R_6_new : A5 = A6) by congruence.
    assert (R_8_new : A7 = A8) by congruence.
    try clear R_2. rename R_2_new into R_2.
    try clear R_3. rename R_3_new into R_3.
    try clear R_4. rename R_4_new into R_4.
    try clear R_6. rename R_6_new into R_6.
    try clear R_8. rename R_8_new into R_8.
    assert (L6_7 : A6 = A7).
    { transitivity (Y @ B6 A1 A1 A1 A1 A5 A5 A7 A7); [transitivity (Y @ B6 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA6 | rewrite <- ?R_2, <- ?R_3, <- ?R_4, <- ?R_6, <- ?R_8; reflexivity] |].
      symmetry. transitivity (Y @ B7 A1 A1 A1 A1 A5 A5 A7 A7); [transitivity (Y @ B7 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA7 | rewrite <- ?R_2, <- ?R_3, <- ?R_4, <- ?R_6, <- ?R_8; reflexivity] |].
      symmetry. apply Y_ext. intro u. rewrite HB6, HB7. hm_norm. reflexivity. }
    assert (R_2_new : A1 = A2) by congruence.
    assert (R_3_new : A1 = A3) by congruence.
    assert (R_4_new : A1 = A4) by congruence.
    assert (R_6_new : A5 = A6) by congruence.
    assert (R_7_new : A5 = A7) by congruence.
    assert (R_8_new : A5 = A8) by congruence.
    try clear R_2. rename R_2_new into R_2.
    try clear R_3. rename R_3_new into R_3.
    try clear R_4. rename R_4_new into R_4.
    try clear R_6. rename R_6_new into R_6.
    try clear R_7. rename R_7_new into R_7.
    try clear R_8. rename R_8_new into R_8.
    assert (L4_5 : A4 = A5).
    { transitivity (Y @ B4 A1 A1 A1 A1 A5 A5 A5 A5); [transitivity (Y @ B4 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA4 | rewrite <- ?R_2, <- ?R_3, <- ?R_4, <- ?R_6, <- ?R_7, <- ?R_8; reflexivity] |].
      symmetry. transitivity (Y @ B5 A1 A1 A1 A1 A5 A5 A5 A5); [transitivity (Y @ B5 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA5 | rewrite <- ?R_2, <- ?R_3, <- ?R_4, <- ?R_6, <- ?R_7, <- ?R_8; reflexivity] |].
      symmetry. apply Y_ext. intro u. rewrite HB4, HB5. hm_norm. reflexivity. }
    assert (R_2_new : A1 = A2) by congruence.
    assert (R_3_new : A1 = A3) by congruence.
    assert (R_4_new : A1 = A4) by congruence.
    assert (R_5_new : A1 = A5) by congruence.
    assert (R_6_new : A1 = A6) by congruence.
    assert (R_7_new : A1 = A7) by congruence.
    assert (R_8_new : A1 = A8) by congruence.
    try clear R_2. rename R_2_new into R_2.
    try clear R_3. rename R_3_new into R_3.
    try clear R_4. rename R_4_new into R_4.
    try clear R_5. rename R_5_new into R_5.
    try clear R_6. rename R_6_new into R_6.
    try clear R_7. rename R_7_new into R_7.
    try clear R_8. rename R_8_new into R_8.
    assert (Hleft : diag f = A1).
    { symmetry. transitivity (Y @ B1 A1 A1 A1 A1 A1 A1 A1 A1); [transitivity (Y @ B1 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA1 | rewrite <- ?R_2, <- ?R_3, <- ?R_4, <- ?R_5, <- ?R_6, <- ?R_7, <- ?R_8; reflexivity] |].
      unfold diag. apply Y_ext. intro u. unfold compile1. rewrite cabs_correct. simpl. rewrite HB1. hm_norm. reflexivity. }
    assert (Hright : A8 = rfd f A1).
    { transitivity (Y @ B8 A1 A1 A1 A1 A1 A1 A1 A1); [transitivity (Y @ B8 A1 A2 A3 A4 A5 A6 A7 A8); [exact EA8 | rewrite <- ?R_2, <- ?R_3, <- ?R_4, <- ?R_5, <- ?R_6, <- ?R_7, <- ?R_8; reflexivity] |].
      unfold rfd. apply Y_ext. intro u. unfold compile1. rewrite cabs_correct. simpl. rewrite HB8. hm_norm. reflexivity. }
    transitivity A1; [exact Hleft |]. transitivity A8; [exact R_8 | rewrite Hleft; exact Hright].
  Qed.

  Theorem inconsistent : forall x y : U, x = y.
  Proof.
    assert (Hall : forall x, x = Y @ I0).
    { intro x.
      assert (Hx1 : x = diag (M1 @ x)).
      { transitivity (Y @ (K @ x)); [symmetry; apply Y_const |].
        unfold diag. apply Y_ext. intro u. unfold compile1. rewrite cabs_correct. simpl. rewrite K_law, H_head. reflexivity. }
      assert (Hx2 : x = diag (M2 @ x)).
      { transitivity (diag (M1 @ x)); [exact Hx1 |].
        transitivity (rfd (M1 @ x) (diag (M1 @ x))); [apply rfd_holds |]. rewrite <- Hx1.
        unfold rfd, diag. apply Y_ext. intro u. unfold compile1. rewrite !cabs_correct. simpl. apply H_step1. }
      assert (Hx3 : x = diag (M3 @ x)).
      { transitivity (diag (M2 @ x)); [exact Hx2 |].
        transitivity (rfd (M2 @ x) (diag (M2 @ x))); [apply rfd_holds |]. rewrite <- Hx2.
        unfold rfd, diag. apply Y_ext. intro u. unfold compile1. rewrite !cabs_correct. simpl. apply H_step2. }
      assert (Hx4 : x = diag (M4 @ x)).
      { transitivity (diag (M3 @ x)); [exact Hx3 |].
        transitivity (rfd (M3 @ x) (diag (M3 @ x))); [apply rfd_holds |]. rewrite <- Hx3.
        unfold rfd, diag. apply Y_ext. intro u. unfold compile1. rewrite !cabs_correct. simpl. apply H_step3. }
      transitivity (diag (M4 @ x)); [exact Hx4 |].
      transitivity (rfd (M4 @ x) (diag (M4 @ x))); [apply rfd_holds |]. rewrite <- Hx4.
      unfold rfd. apply Y_ext. intro u. unfold compile1. rewrite cabs_correct. simpl. rewrite H_last, I0_law. reflexivity. }
    intros x y. rewrite (Hall x), (Hall y). reflexivity.
  Qed.
End HM4_Inconsistency.

Print Assumptions inconsistent.
