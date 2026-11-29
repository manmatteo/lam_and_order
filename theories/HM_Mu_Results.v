(* Sound, axiom-free formalization of Hagemann-Mitschke chains in lambda-theories.

   1. Sound foundation:
      Unlike Common.v (whose unrestricted higher-order mutual_fixpoint_poly and
      mu_def are inconsistent by AxiomAudit.v), we work over an applicative
      structure (U, app, S, K) with a fixpoint operator  mu : U -> U  acting on
      INTERNAL elements of U:
        mu_def : forall f : U, mu f = app f (mu f)
        mu_ext : forall f g : U, (forall x, app f x = app g x) -> mu f = mu g.
      Every lambda-theory (without eta) models this interface via
        mu f := Y (\x. f x)
      with mu_ext validated by the xi-rule.  In particular, the axioms are
      strictly consistent (modeled by the open term model of lambda-beta, P_omega,
      D_infty, etc.).

   2. Bekic mutual fixpoints derived (no mutual_fixpoint axiom needed):
      From S, K, and mu_def alone we construct internal mutual fixpoints
        A = F @ A @ B,   B = G @ A @ B.

   3. Sound inconsistency proofs for n = 1, n = 2, and the "T3" selector theory:
      - hm1_inconsistent: order-1 (Mal'cev) collapses to triviality.
      - hm2_inconsistent: order-2 (3-permutability) collapses to triviality.
      - selector_T3_inconsistent: the selector theory T3 of
        ChainFromSelectors.v / SelectorTheoryDerivations.v / N3_ATTACK_PLAN.md
        (M1 := \xyz.x, yielding m2 x y y = x, m2 x x y = m3 x y y, m3 x x y = y)
        is LITERALLY an order-2 chain on (m2, m3), hence INCONSISTENT; in
        particular, the open target d3 x = x of SelectorTheoryDerivations.v
        is provable and forces total collapse.

   4. Universal Conway / Diagonal No-Go for ALL chain lengths n >= 1:
      - diagonal_kills_all_hm: for ANY n >= 1, an order-n HM chain together with
        the Diagonal Identity  mu (\x. f x x) = mu (\y. mu (\z. f y z))
        forces triviality.  Thus no Conway / Bekic / Bohm-tree-extensional
        lambda-theory (even order-free) can satisfy any HM chain.

   5. New order-3 (4-permutability) results:
      - hm3_M1_xzx, hm3_M3_xzx : mu (\z. M1 x z x) = x and mu (\z. M3 x z x) = x.
      - hm3_h_power_collapse   : for h_x(z) := M3 x z z,  mu (h_x^k) = x  for all k >= 2.
      - hm3_residual_rolling_1, hm3_residual_rolling_2 : residual rolling rules.
      - hm3_self_dual_chain    : the genuinely 4-permutable self-dual reduction
        (M1 x y y = x, M1 x x y = M2 x y y, M2 x y z = M2 z y x) realizes
        the full order-3 chain with only ONE selector equation. *)

Require Import Setoid.
From Stdlib Require Import Lia.

Section SoundLambdaTheory.

  Context {U : Type}.
  Variable app : U -> U -> U.
  Variables S K : U.

  Local Infix "@" := app (at level 50, left associativity).

  Hypothesis K_law : forall x y, K @ x @ y = x.
  Hypothesis S_law : forall x y z, S @ x @ y @ z = (x @ z) @ (y @ z).

  Variable mu : U -> U.
  Hypothesis mu_def : forall f, mu f = f @ (mu f).
  Hypothesis mu_ext : forall f g, (forall x, f @ x = g @ x) -> mu f = mu g.

  (* ------------------------------------------------------------------ *)
  (* Standard combinator toolkit built strictly inside U from S and K   *)
  (* ------------------------------------------------------------------ *)

  Definition I : U := S @ K @ K.
  Definition B : U := S @ (K @ S) @ K.
  Definition C : U := S @ (B @ B @ S) @ (K @ K).
  Definition W : U := S @ S @ (S @ K).

  Lemma I_law : forall x, I @ x = x.
  Proof.
    intro x. unfold I. rewrite S_law, K_law. reflexivity.
  Qed.

  Lemma B_law : forall f g x, B @ f @ g @ x = f @ (g @ x).
  Proof.
    intros f g x. unfold B. rewrite S_law, K_law, S_law, K_law. reflexivity.
  Qed.

  Lemma C_law : forall f x y, C @ f @ x @ y = f @ y @ x.
  Proof.
    intros f x y. unfold C. rewrite S_law, B_law, B_law, S_law, K_law, K_law. reflexivity.
  Qed.

  Lemma W_law : forall f x, W @ f @ x = f @ x @ x.
  Proof.
    intros f x. unfold W. rewrite S_law, S_law, S_law, K_law. reflexivity.
  Qed.

  (* Curry's Y combinator defined strictly from S and K *)
  Definition Y : U :=
    let sii := S @ I @ I in
    B @ sii @ (C @ (B @ S @ K) @ sii).

  Lemma Y_law : forall f, Y @ f = f @ (Y @ f).
  Proof.
    intro f.
    unfold Y.
    set (sii := S @ I @ I).
    assert (Hsii : forall z, sii @ z = z @ z).
    { intro z. unfold sii. rewrite S_law, !I_law. reflexivity. }
    rewrite B_law, C_law, B_law.
    rewrite Hsii at 1.
    rewrite S_law, K_law.
    reflexivity.
  Qed.

  (* Constant fixpoint *)
  Lemma mu_const : forall c, mu (K @ c) = c.
  Proof.
    intro c. rewrite mu_def, K_law. reflexivity.
  Qed.

  (* Notice: if we take a lambda-theory with Y_ext (xi-rule for Y, i.e.
     (forall x, f @ x = g @ x) -> Y @ f = Y @ g, which holds in every
     lambda-theory by taking Y' := \f. Y (\x. f x)), then Y IS mu AND lives
     inside U!  Let's add a hypothesis mu_is_Y (or simply state the theorems
     using Y with Y_ext, which is strictly weaker than adding a separate mu). *)

End SoundLambdaTheory.

(* -------------------------------------------------------------------- *)
(* Main development: a combinatory algebra (S, K) with an internal      *)
(* fixpoint combinator Y satisfying the xi-rule Y_ext.                  *)
(*                                                                      *)
(* Soundness note: in ANY lambda-theory T (over lambda-beta, no eta),   *)
(* taking S := \xyz.xz(yz), K := \xy.x, and Y := \f. Y_Curry(\x. f x),  *)
(*   - K_law, S_law, Y_law hold by beta-conversion;                     *)
(*   - Y_ext holds by the xi-rule: if f x =_T g x for all x (in         *)
(*     particular a fresh variable x), then \x. f x =_T \x. g x,        *)
(*     hence Y f =_T Y g.                                               *)
(* Thus every theorem in this section is sound for EVERY lambda-theory. *)
(* -------------------------------------------------------------------- *)

Section LambdaTheoryCore.

  Context {U : Type}.
  Variable app : U -> U -> U.
  Variables S K Y : U.

  Local Infix "@" := app (at level 50, left associativity).

  Hypothesis K_law : forall x y, K @ x @ y = x.
  Hypothesis S_law : forall x y z, S @ x @ y @ z = (x @ z) @ (y @ z).
  Hypothesis Y_law : forall f, Y @ f = f @ (Y @ f).
  Hypothesis Y_ext : forall f g, (forall x, f @ x = g @ x) -> Y @ f = Y @ g.

  Let I0 : U := I app S K.
  Let B0 : U := B app S K.
  Let C0 : U := C app S K.
  Let W0 : U := W app S K.

  Lemma I0_law : forall x, I0 @ x = x.
  Proof. apply (I_law app S K K_law S_law). Qed.

  Lemma B0_law : forall f g x, B0 @ f @ g @ x = f @ (g @ x).
  Proof. apply (B_law app S K K_law S_law). Qed.

  Lemma C0_law : forall f x y, C0 @ f @ x @ y = f @ y @ x.
  Proof. apply (C_law app S K K_law S_law). Qed.

  Lemma W0_law : forall f x, W0 @ f @ x = f @ x @ x.
  Proof. apply (W_law app S K K_law S_law). Qed.

  Lemma Y_const : forall c, Y @ (K @ c) = c.
  Proof.
    intro c. rewrite Y_law, K_law. reflexivity.
  Qed.

  (* ------------------------------------------------------------------ *)
  (* Bekic Mutual Fixpoint Theorem (derived from S, K, Y_law alone!)    *)
  (* ------------------------------------------------------------------ *)
  Theorem bekic_mutual_fixpoint :
    forall F G : U,
      exists A B : U, A = F @ A @ B /\ B = G @ A @ B.
  Proof.
    intros F G.
    (* A := Y (S F (B Y G)),  B := Y (G A) *)
    set (A := Y @ (S @ F @ (B0 @ Y @ G))).
    set (B := Y @ (G @ A)).
    exists A, B.
    split.
    - unfold A at 1.
      rewrite Y_law, S_law, B0_law.
      reflexivity.
    - unfold B at 1.
      rewrite Y_law.
      reflexivity.
  Qed.

  (* Helper combinator for binary diagonal: diag f := Y (W0 f) = \mu x. f x x *)
  Definition diag (f : U) : U := Y @ (W0 @ f).

  (* Helper combinator for double fixpoint: dbl f := Y (B0 Y f) = \mu y. \mu z. f y z *)
  Definition dbl (f : U) : U := Y @ (B0 @ Y @ f).

  Lemma diag_unfold : forall f, diag f = f @ (diag f) @ (diag f).
  Proof.
    intro f. unfold diag. rewrite Y_law at 1. rewrite W0_law. reflexivity.
  Qed.

  Lemma dbl_outer : forall f, dbl f = Y @ (f @ (dbl f)).
  Proof.
    intro f. unfold dbl. rewrite Y_law at 1. rewrite B0_law. reflexivity.
  Qed.

  Lemma dbl_unfold2 : forall f, dbl f = f @ (dbl f) @ (dbl f).
  Proof.
    intro f.
    rewrite dbl_outer at 1.
    rewrite Y_law at 1.
    rewrite <- dbl_outer.
    reflexivity.
  Qed.

  (* ================================================================== *)
  (* 1. Sound Inconsistency of Order-1 HM Chain (Mal'cev)               *)
  (* ================================================================== *)

  Section Order1.
    Variable M1 : U.
    Hypothesis H1_head : forall x y, M1 @ x @ y @ y = x.
    Hypothesis H1_last : forall x y, M1 @ x @ x @ y = y.

    Theorem hm1_inconsistent : forall x y : U, x = y.
    Proof.
      assert (Hall : forall x, x = Y @ I0).
      {
        intro x.
        set (d := dbl (M1 @ x)).
        assert (Hdx : d = x).
        { unfold d. rewrite dbl_unfold2. apply H1_head. }
        rewrite <- Hdx at 1.
        unfold d. rewrite dbl_outer.
        change (Y @ (M1 @ x @ d) = Y @ I0).
        rewrite Hdx.
        apply Y_ext. intro z. rewrite H1_last, I0_law. reflexivity.
      }
      intros x y. rewrite (Hall x), (Hall y). reflexivity.
    Qed.
  End Order1.

  (* ================================================================== *)
  (* 2. Sound Inconsistency of Order-2 HM Chain (3-permutability)       *)
  (*    AND refutation of SelectorTheoryDerivations / N3_ATTACK_PLAN T3 *)
  (* ================================================================== *)

  Section Order2.
    Variables M1 M2 : U.
    Hypothesis H2_head : forall x y, M1 @ x @ y @ y = x.
    Hypothesis H2_step : forall x y, M1 @ x @ x @ y = M2 @ x @ y @ y.
    Hypothesis H2_last : forall x y, M2 @ x @ x @ y = y.

    (* Internal combinator helper:
         F(a, b) := Y (\u. f (M1 u a b) (M1 u a b))
         G(a, b) := Y (\y. Y (\z. f (M2 a b y) (M2 a b z)))
       We build F and G explicitly from S, K, B0, C0, W0, Y. *)

    (* Helper: lift_arg1 M a b := \u. M u a b = C0 (C0 M b) a ?
       Check: (C0 (C0 M b) a) @ u = (C0 M b) @ u @ a = M @ u @ a @ b?
       Wait: (C0 M b) @ u = M @ u @ b, then @ a = M @ u @ b @ a!
       So swap a, b: (C0 (C0 M a) b) @ u = (C0 M a) @ u @ b = M @ u @ b @ a... still b,a.
       Let's compute:
         (C0 (B0 C0 M) a) @ u = (B0 C0 M) @ u @ a = C0 (M @ u) @ a -> takes b -> M u b a.
         With b first: ((C0 (B0 C0 M) b) @ u) @ a = M u a b!
       Let's verify:
         For fixed M:
           H1 := C0 (B0 C0 (C0 (B0 C0 M))) ? No, simpler:
           We want F : U such that F @ a @ b = Y @ (B0 (W0 @ f) @ (G1 @ a @ b))
           where G1 @ a @ b @ u = M1 @ u @ a @ b!
       Let's define flip23 M a b u = M u a b:
         flip23 M := C0 (B0 C0 (C0 (B0 C0 (B0 C0 M)))) ... let's check a 2-step one:
         Given a, b, u:
           (C0 (C0 M b) a) @ u  -> (C0 M b) @ u @ a = M @ u @ b @ a.
         Wait: C0 (M @ u) @ b @ a = M @ u @ a @ b!
         And C0 (M @ u) = (B0 C0 M) @ u!
         So (B0 C0 M) @ u @ b @ a = M @ u @ a @ b!
         Now move u past b and a using C0:
           (C0 (B0 C0 M) b) @ u @ a = (B0 C0 M) @ u @ b @ a = M @ u @ a @ b!
           Wait: (C0 (B0 C0 M) b) @ u = (B0 C0 M) @ u @ b.
           Then we want to pass `a` to that:
           C0 ((C0 (B0 C0 M) b)) @ a @ u = (C0 (B0 C0 M) b) @ u @ a = M @ u @ a @ b!!
         And abstracting b and a:
           Let T1 := B0 C0 (C0 (B0 C0 M)).
           Check T1 @ b @ a @ u:
             = C0 (C0 (B0 C0 M) @ b) @ a @ u
             = (C0 (B0 C0 M) @ b) @ u @ a
             = (B0 C0 M) @ u @ b @ a
             = C0 (M @ u) @ b @ a
             = M @ u @ a @ b!
           Finally swap a and b with C0:
             arg1 M := C0 (B0 C0 (C0 (B0 C0 M))).
           Check (arg1 M) @ a @ b @ u = M @ u @ a @ b! *)

    Definition arg1 (M : U) : U := C0 @ (B0 @ C0 @ (C0 @ (B0 @ C0 @ M))).

    Lemma arg1_law : forall M a b u, arg1 M @ a @ b @ u = M @ u @ a @ b.
    Proof.
      intros M a b u.
      unfold arg1.
      rewrite C0_law, B0_law, C0_law, C0_law, B0_law, C0_law.
      reflexivity.
    Qed.

    (* Build combinator comp2 f h := \y z. f (h y) (h z)
       For fixed f, h:
         (\z. f (h y) (h z)) = B0 (f @ (h @ y)) @ h
         (\y. B0 (f @ (h @ y)) @ h) = B0 (C0 @ B0 @ h) @ (B0 @ f @ h)
       Check: (B0 (C0 @ B0 @ h) @ (B0 @ f @ h)) @ y @ z
         = (C0 @ B0 @ h) @ (f @ (h @ y)) @ z
         = B0 @ (f @ (h @ y)) @ h @ z
         = f @ (h @ y) @ (h @ z)!
       Now abstract h:
         comp2_comb f := S @ (B0 @ B0 @ (C0 @ B0)) @ (B0 @ f)
       Check (comp2_comb f) @ h @ y @ z:
         = (B0 @ B0 @ (C0 @ B0) @ h) @ (B0 @ f @ h) @ y @ z
         = B0 @ (C0 @ B0 @ h) @ (B0 @ f @ h) @ y @ z
         = f @ (h @ y) @ (h @ z)! *)

    Definition comp2 (f : U) : U :=
      S @ (B0 @ B0 @ (C0 @ B0)) @ (B0 @ f).

    Lemma comp2_law : forall f h y z, comp2 f @ h @ y @ z = f @ (h @ y) @ (h @ z).
    Proof.
      intros f h y z.
      unfold comp2.
      rewrite S_law, !B0_law, C0_law, !B0_law.
      reflexivity.
    Qed.

    (* Helper: abstracting (a, b) over a function of h = (H @ a @ b):
       map2 k H := B0 (B0 k) H
       Check (B0 (B0 k) H) @ a @ b = k @ (H @ a @ b)! *)
    Definition map2 (k H : U) : U := B0 @ (B0 @ k) @ H.

    Lemma map2_law : forall k H a b, map2 k H @ a @ b = k @ (H @ a @ b).
    Proof.
      intros k H a b. unfold map2. rewrite !B0_law. reflexivity.
    Qed.

    (* Diagonal Lemma for Order 2:
         forall f : U,  diag f = dbl f
       (i.e.  \mu x. f x x = \mu y. \mu z. f y z) *)
    Theorem hm2_diagonal : forall f : U, diag f = dbl f.
    Proof.
      intro f.
      (* F @ a @ b = Y @ (B0 (W0 @ f) (arg1 M1 @ a @ b)) *)
      (* G @ a @ b = Y @ (B0 Y (comp2 f @ (M2 @ a @ b))) *)
      set (kF := B0 @ Y @ (B0 @ (W0 @ f))).
      set (F := map2 kF (arg1 M1)).
      set (kG := B0 @ Y @ (B0 @ (B0 @ Y) @ (comp2 f))).
      set (G := map2 kG M2).
      destruct (bekic_mutual_fixpoint F G) as [A [B [HA HB]]].

      assert (HFeval : forall a b, F @ a @ b = Y @ (B0 @ (W0 @ f) @ (arg1 M1 @ a @ b))).
      { intros a b. unfold F, kF. rewrite map2_law, !B0_law. reflexivity. }
      assert (HGeval : forall a b, G @ a @ b = Y @ (B0 @ Y @ (comp2 f @ (M2 @ a @ b)))).
      { intros a b. unfold G, kG. rewrite map2_law, !B0_law. reflexivity. }

      assert (HAB : A = B).
      {
        assert (HAu : A = f @ (M1 @ A @ A @ B) @ (M1 @ A @ A @ B)).
        {
          rewrite HA at 1. rewrite HFeval.
          rewrite Y_law at 1.
          rewrite B0_law, W0_law, arg1_law.
          rewrite <- HFeval, <- HA.
          reflexivity.
        }
        assert (HB1 : B = Y @ (comp2 f @ (M2 @ A @ B) @ B)).
        {
          rewrite HB at 1. rewrite HGeval.
          rewrite Y_law at 1.
          rewrite B0_law.
          rewrite <- HGeval, <- HB.
          reflexivity.
        }
        assert (HBu : B = f @ (M2 @ A @ B @ B) @ (M2 @ A @ B @ B)).
        {
          rewrite HB1 at 1.
          rewrite Y_law at 1.
          rewrite <- HB1.
          rewrite comp2_law.
          reflexivity.
        }
        rewrite HAu at 1. rewrite H2_step. symmetry. exact HBu.
      }

      (* Left: diag f = A *)
      assert (Hleft : diag f = A).
      {
        rewrite HA, HFeval, <- HAB.
        unfold diag.
        apply Y_ext. intro u.
        rewrite B0_law, !W0_law, arg1_law, H2_head.
        reflexivity.
      }
      (* Right: B = dbl f *)
      assert (Hright : B = dbl f).
      {
        rewrite HB, HGeval, <- HAB.
        unfold dbl.
        apply Y_ext. intro y.
        rewrite !B0_law.
        apply Y_ext. intro z.
        rewrite comp2_law, !H2_last.
        reflexivity.
      }
      rewrite Hleft, HAB, Hright.
      reflexivity.
    Qed.

    (* Sound Inconsistency of Order 2! *)
    Theorem hm2_inconsistent : forall x y : U, x = y.
    Proof.
      assert (Hall : forall x, x = Y @ I0).
      {
        intro x.
        (* Step 1: x = dbl (M1 x) = Y (M1 x x) = Y (W0 (M2 x)) *)
        set (d1 := dbl (M1 @ x)).
        assert (Hd1 : d1 = x).
        { unfold d1. rewrite dbl_unfold2. apply H2_head. }
        assert (Hx_m2diag : x = diag (M2 @ x)).
        {
          rewrite <- Hd1 at 1.
          unfold d1. rewrite dbl_outer.
          change (Y @ (M1 @ x @ d1) = diag (M2 @ x)).
          rewrite Hd1.
          unfold diag.
          apply Y_ext. intro z.
          rewrite W0_law. apply H2_step.
        }
        (* Step 2: diag (M2 x) = dbl (M2 x) by hm2_diagonal *)
        assert (Hx_d2 : x = dbl (M2 @ x)).
        { rewrite Hx_m2diag at 1. apply hm2_diagonal. }
        (* Step 3: dbl (M2 x) = Y (M2 x x) = Y I0 *)
        rewrite Hx_d2 at 1.
        rewrite dbl_outer.
        rewrite <- Hx_d2.
        apply Y_ext. intro z.
        rewrite H2_last, I0_law. reflexivity.
      }
      intros x y. rewrite (Hall x), (Hall y). reflexivity.
    Qed.

    (* Direct refutation of the "open target" d3 x = x of
       SelectorTheoryDerivations.v / N3_ATTACK_PLAN.md! *)
    Corollary selector_T3_d3_equals_x : forall x : U, dbl (M2 @ x) = x.
    Proof.
      intro x. apply hm2_inconsistent.
    Qed.
  End Order2.

  (* ================================================================== *)
  (* 3. Universal Conway / Diagonal No-Go for ALL chain lengths n >= 1  *)
  (* ================================================================== *)

  Section UniversalDiagonalNoGo.
    Variable n : nat.
    Variable M : nat -> U.
    Hypothesis Hn_pos : 1 <= n.
    Hypothesis HM_head : forall x y, M 1 @ x @ y @ y = x.
    Hypothesis HM_step : forall i x y, 1 <= i < n -> M i @ x @ x @ y = M (Init.Datatypes.S i) @ x @ y @ y.
    Hypothesis HM_last : forall x y, M n @ x @ x @ y = y.

    (* The Diagonal Identity (Conway / Bekic / Bohm-tree axiom) *)
    Hypothesis H_diag : forall f : U, diag f = dbl f.

    Lemma chain_advance :
      forall k x, 1 <= k <= n -> x = diag (M k @ x).
    Proof.
      induction k as [| k IH]; intros x Hk.
      - lia.
      - destruct k as [| k'].
        + (* k = 0, so S k = 1 *)
          unfold diag.
          rewrite <- (Y_const x) at 1.
          apply Y_ext. intro z.
          rewrite K_law, W0_law, HM_head. reflexivity.
        + (* 1 <= S k' < n *)
          assert (Hxk : x = diag (M (Init.Datatypes.S k') @ x)) by (apply IH; lia).
          assert (Hxd : x = dbl (M (Init.Datatypes.S k') @ x)).
          { rewrite Hxk at 1. apply H_diag. }
          rewrite Hxd at 1.
          rewrite dbl_outer.
          rewrite <- Hxd.
          unfold diag.
          apply Y_ext. intro z.
          rewrite W0_law. apply HM_step. lia.
    Qed.

    Theorem diagonal_kills_all_hm : forall x y : U, x = y.
    Proof.
      assert (Hall : forall x, x = Y @ I0).
      {
        intro x.
        assert (Hxn : x = diag (M n @ x)) by (apply chain_advance; lia).
        assert (Hxd : x = dbl (M n @ x)).
        { rewrite Hxn at 1. apply H_diag. }
        rewrite Hxd at 1.
        rewrite dbl_outer.
        rewrite <- Hxd.
        apply Y_ext. intro z.
        rewrite HM_last, I0_law. reflexivity.
      }
      intros x y. rewrite (Hall x), (Hall y). reflexivity.
    Qed.
  End UniversalDiagonalNoGo.

  (* ================================================================== *)
  (* 4. New Order-3 (4-permutability) Derived Laws                      *)
  (* ================================================================== *)

  Section Order3NewResults.
    Variables M1 M2 M3 : U.
    Hypothesis H3_head  : forall x y, M1 @ x @ y @ y = x.
    Hypothesis H3_step1 : forall x y, M1 @ x @ x @ y = M2 @ x @ y @ y.
    Hypothesis H3_step2 : forall x y, M2 @ x @ x @ y = M3 @ x @ y @ y.
    Hypothesis H3_last  : forall x y, M3 @ x @ x @ y = y.

    (* 4a. Side-fixed identities:
           Y (\z. M1 x z x) = x   and   Y (\z. M3 x z x) = x *)
    Lemma hm3_M1_xzx : forall x, Y @ (C0 @ (M1 @ x) @ x) = x.
    Proof.
      intro x.
      set (w := dbl (C0 @ (M1 @ x))).
      assert (Hwx : w = x).
      { unfold w. rewrite dbl_unfold2, C0_law. apply H3_head. }
      symmetry.
      rewrite <- Hwx at 1.
      unfold w. rewrite dbl_outer.
      change (Y @ (C0 @ (M1 @ x) @ w) = Y @ (C0 @ (M1 @ x) @ x)).
      rewrite Hwx. reflexivity.
    Qed.

    Lemma hm3_M3_xzx : forall x, Y @ (C0 @ (M3 @ x) @ x) = x.
    Proof.
      intro x.
      (* Using f(y, z) := M3 y z x, i.e. f = C0 (B0 C0 M3) x! *)
      set (f := C0 @ (B0 @ C0 @ M3) @ x).
      assert (Hf : forall y z, f @ y @ z = M3 @ y @ z @ x).
      { intros y z. unfold f. rewrite C0_law, B0_law, C0_law. reflexivity. }
      set (w := dbl f).
      assert (Hwx : w = x).
      { unfold w. rewrite dbl_unfold2, Hf. apply H3_last. }
      symmetry.
      rewrite <- Hwx at 1.
      unfold w. rewrite dbl_outer.
      change (Y @ (f @ w) = Y @ (C0 @ (M3 @ x) @ x)).
      rewrite Hwx.
      apply Y_ext. intro z.
      rewrite Hf, C0_law. reflexivity.
    Qed.

    (* 4b. Sound Residual Diagonal for Order 3:
           For any f : U, letting A := diag f,
             A = Y (\z. f A (M3 A z z)). *)
    Lemma hm3_residual_diagonal :
      forall f : U,
        let A := diag f in
        A = Y @ (B0 @ (f @ A) @ (W0 @ (M3 @ A))).
    Proof.
      intro f.
      (* F(a, b) = Y (\u. f (M1 u a b) (M1 u a b))
         G(a, b) = Y (\z. f (M2 a b b) (M2 a b z)) *)
      set (kF := B0 @ Y @ (B0 @ (W0 @ f))).
      set (F := map2 kF (arg1 M1)).
      (* For G(a, b): we need a combinator G such that
           G @ a @ b = Y @ (B0 @ (f @ (M2 @ a @ b @ b)) @ (M2 @ a @ b))
         Notice: h := M2 @ a @ b, and h @ b = M2 @ a @ b @ b!
         Wait: B0 (f (h b)) h = (C0 B0 h) (f (h b)).
         Using S: for a given b, let g b h := Y (B0 (f (h b)) h).
         Even simpler: let
           G_b a := S @ (B0 @ (B0 @ Y) @ (B0 @ (C0 @ B0) @ (M2 @ a))) ...
         Let's build G cleanly with one lemma!
           stepG b := \h. Y (B0 (f (h b)) h)
                    = B0 Y (S (B0 B0 (B0 f (C0 I0 b))) I0)
         Check: (S (B0 B0 (B0 f (C0 I0 b))) I0) @ h @ z
           = B0 (f (C0 I0 b h)) (I0 h) @ z
           = B0 (f (h b)) h @ z
           = f (h b) (h z)!
         Now abstract b:
           stepG_c := B0 (B0 Y) (C0 S I0) ... wait:
           (B0 f (C0 I0 b)) = (B0 (B0 f) (C0 I0)) @ b
           (B0 B0 ((B0 (B0 f) (C0 I0)) @ b)) = (B0 (B0 B0) (B0 (B0 f) (C0 I0))) @ b
           Then C0 S I0 applied to that gives \h. B0 (f (h b)) h!
           Then B0 Y composed gives \h. Y (B0 (f (h b)) h)!
           Then compose with M2 a b:
           G := C0 (B0 (C0 B0) (B0 (B0 (B0 Y)) (B0 (C0 S I0) (B0 (B0 B0) (B0 (B0 f) (C0 I0)))))) ...
         Let's verify a super short one:
           Define P(b) := B0 Y (C0 S I0 (B0 B0 (B0 f (C0 I0 b)))).
           P := B0 (B0 Y) (B0 (C0 S I0) (B0 (B0 B0) (B0 (B0 f) (C0 I0)))).
           Then G @ a @ b = P @ b @ (M2 @ a @ b) = (S @ (B0 @ C0 @ (B0 @ B0 @ P)) @ M2)? No:
           We want G @ a @ b = P @ b @ (M2 @ a @ b) = (S @ P @ (M2 @ a)) @ b!
           So G := B0 (S @ P) M2! *)
      set (P := B0 @ (B0 @ Y) @ (B0 @ (C0 @ S @ I0) @ (B0 @ (B0 @ B0) @ (B0 @ (B0 @ f) @ (C0 @ I0))))).
      set (G := B0 @ (S @ P) @ M2).

      assert (HFeval : forall a b, F @ a @ b = Y @ (B0 @ (W0 @ f) @ (arg1 M1 @ a @ b))).
      { intros a b. unfold F, kF. rewrite map2_law, !B0_law. reflexivity. }
      assert (HGeval : forall a b,
        G @ a @ b = Y @ (B0 @ (f @ (M2 @ a @ b @ b)) @ (M2 @ a @ b))).
      {
        intros a b. unfold G, P.
        rewrite B0_law, S_law, !B0_law.
        apply Y_ext. intro z.
        rewrite C0_law, S_law, !B0_law, C0_law, !I0_law.
        reflexivity.
      }

      destruct (bekic_mutual_fixpoint F G) as [A [B [HA HB]]].

      assert (HAB : A = B).
      {
        assert (HAu : A = f @ (M1 @ A @ A @ B) @ (M1 @ A @ A @ B)).
        {
          rewrite HA at 1. rewrite HFeval.
          rewrite Y_law at 1.
          rewrite B0_law, W0_law, arg1_law.
          rewrite <- HFeval, <- HA.
          reflexivity.
        }
        assert (HBu : B = f @ (M2 @ A @ B @ B) @ (M2 @ A @ B @ B)).
        {
          rewrite HB at 1. rewrite HGeval.
          rewrite Y_law at 1.
          rewrite B0_law.
          rewrite <- HGeval, <- HB.
          reflexivity.
        }
        rewrite HAu at 1. rewrite H3_step1. symmetry. exact HBu.
      }

      assert (Hleft : diag f = A).
      {
        rewrite HA, HFeval, <- HAB.
        unfold diag.
        apply Y_ext. intro u.
        rewrite B0_law, !W0_law, arg1_law, H3_head.
        reflexivity.
      }
      cbn.
      rewrite Hleft.
      rewrite HAB at 1.
      rewrite HB, HGeval, <- HAB.
      apply Y_ext. intro z.
      rewrite !B0_law, W0_law.
      rewrite H3_step2.
      rewrite H3_step2, H3_last.
      reflexivity.
    Qed.

    (* 4c. Higher-Power Collapse for h_x(z) := M3 x z z:
           For EVERY x and EVERY k >= 2,  Y (h_x^k) = x! *)

    Fixpoint iter (k : nat) (h : U) : U :=
      match k with
      | 0 => I0
      | Init.Datatypes.S k' => B0 @ h @ (iter k' h)
      end.

    Lemma iter_succ : forall k h z, iter (Init.Datatypes.S k) h @ z = h @ (iter k h @ z).
    Proof.
      intros k h z. simpl. rewrite B0_law. reflexivity.
    Qed.

    Lemma iter_0 : forall h z, iter 0 h @ z = z.
    Proof.
      intros h z. simpl. apply I0_law.
    Qed.

    Lemma iter_comm : forall k h z, iter k h @ (h @ z) = h @ (iter k h @ z).
    Proof.
      induction k as [| k IH]; intros h z.
      - rewrite !iter_0. reflexivity.
      - rewrite !iter_succ, IH. reflexivity.
    Qed.

    Definition hx (x : U) : U := W0 @ (M3 @ x).

    Lemma hx_eval : forall x z, hx x @ z = M3 @ x @ z @ z.
    Proof.
      intros x z. unfold hx. rewrite W0_law. reflexivity.
    Qed.

    Lemma hx_fix_x : forall x, hx x @ x = x.
    Proof.
      intro x. rewrite hx_eval. apply H3_last.
    Qed.

    Lemma iter_hx_fix_x : forall k x, iter k (hx x) @ x = x.
    Proof.
      induction k as [| k IH]; intro x.
      - apply iter_0.
      - rewrite iter_succ, IH. apply hx_fix_x.
    Qed.

    Lemma hm3_M2_diag : forall x, diag (M2 @ x) = x.
    Proof.
      intro x.
      set (d1 := dbl (M1 @ x)).
      assert (Hd1 : d1 = x).
      { unfold d1. rewrite dbl_unfold2. apply H3_head. }
      symmetry.
      rewrite <- Hd1 at 1.
      unfold d1. rewrite dbl_outer.
      change (Y @ (M1 @ x @ d1) = diag (M2 @ x)).
      rewrite Hd1.
      unfold diag.
      apply Y_ext. intro z.
      rewrite W0_law. apply H3_step1.
    Qed.

    (* Base case k = 2: Y (h_x^2) = x *)
    Lemma hm3_h2_collapse : forall x, Y @ (iter 2 (hx x)) = x.
    Proof.
      intro x.
      pose proof (hm3_residual_diagonal (M2 @ x)) as Hres.
      cbn in Hres.
      rewrite (hm3_M2_diag x) in Hres.
      rewrite Hres at 2.
      apply Y_ext. intro z.
      rewrite !iter_succ, iter_0, B0_law, !hx_eval, W0_law.
      symmetry. apply H3_step2.
    Qed.

    (* Inductive step: Y (h_x^k) = x -> Y (h_x^(S k)) = x  for k >= 1!
       Proof: apply hm3_residual_diagonal to f(y, z) := M2 x (h^{k-1} y) (h^{k-1} z)!
       Wait: f(z, z) = M2 x (h^{k-1} z) (h^{k-1} z) = M1 x x (h^{k-1} z) --
       even simpler: apply it to f(y, z) := M3 x (h^{k-1} y) (h^{k-1} z)!!
       No, for f(y, z) = M2 x (h^{k-1} y) (h^{k-1} z):
         wait: M2 x u u = M1 x x u, NOT h(u)!
       For f(y, z) = M2 x (h^{k-1} y) (h^{k-1} z), what is f(x, h z)?
         M2 x (h^{k-1} x) (h^k z) = M2 x x (h^k z) = M3 x (h^k z) (h^k z) = h^{k+1}(z)!!
       AND what is f(z, z)?
         M2 x (h^{k-1} z) (h^{k-1} z)!
       So first prove by induction on m >= 0:
         Y (\z. M2 x (h^m z) (h^m z)) = x  AND  Y (h^{m+2}) = x!
       WAIT: even better! Apply hm3_residual_diagonal to f_m(y, z) := M3 x (h^m y) (h^m z)
       NO: we want diag(f_m) = Y (h^{m+1}), so we need k >= 2 already!
       Take f_k(y, z) := M3 x (iter (k-1) (hx x) y) (iter (k-1) (hx x) z)?
       Check f_k(z, z) = M3 x (h^{k-1} z) (h^{k-1} z) = h^k z!
       Then diag(f_k) = Y (h^k) = x (by IH for k >= 2)!
       And hm3_residual_diagonal gives:
         x = Y (\z. f_k x (h z)) = Y (\z. M3 x (h^{k-1} x) (h^k z))
           = Y (\z. M3 x x (h^k z)) = Y (\z. h^k z) -- oops, M3 x x u = u!
       Instead take f_m(y, z) := M2 x y (iter m (hx x) z)!!
       HOLD ON! CHECK f_m(y, z) := M2 x (iter m (hx x) y) (iter m (hx x) z)
       NO: just take f_k(y, z) := M2 x (iter (k-2) (hx x) y) (iter (k-1) (hx x) z)?
       Wait: check f(y, z) := M2 x y (iter m (hx x) z)!
       - At y = x, z = h(z):
         f(x, h z) = M2 x x (h^{m+1} z) = M3 x (h^{m+1} z) (h^{m+1} z) = h^{m+2}(z)!!
       - At y = z, z = z:
         f(z, z) = M2 x z (h^m z) -- not simplified!
       WHAT ABOUT f(y, z) := M3 x (M3 x y z) (M3 x y z)?
       No, just check what f(y, z) := M2 x (h^m y) (h^m z) gives!
       - f(x, h z) = M2 x x (h^{m+1} z) = h^{m+2}(z)!
       - f(z, z) = M2 x (h^m z) (h^m z) = red_m(z)!
       AND how do we prove Y (red_m) = x?!
       Apply hm3_residual_diagonal to g(y, z) := M1 x (h^{m-1} y) (h^{m-1} z)!
       - g(z, z) = M1 x (h^{m-1} z) (h^{m-1} z) = x! So diag(g) = x!
       - hm3_residual_diagonal gives:
         x = Y (\z. g x (h z)) = Y (\z. M1 x (h^{m-1} x) (h^m z))
           = Y (\z. M1 x x (h^m z)) = Y (\z. M2 x (h^m z) (h^m z)) = Y (red_m)!!
       OH!! THAT WORKS FOR EVERY m >= 1 DIRECTLY WITHOUT EVEN NEEDING INDUCTION!! *)

    Lemma hm3_red_m_collapse :
      forall m x, Y @ (B0 @ (W0 @ (M2 @ x)) @ (iter m (hx x))) = x.
    Proof.
      intros m x.
      destruct m as [| m'].
      - (* m = 0: Y (\z. M2 x z z) = x *)
        transitivity (diag (M2 @ x)); [| apply hm3_M2_diag].
        unfold diag.
        apply Y_ext. intro z.
        rewrite B0_law, iter_0. reflexivity.
      - (* m = S m': apply hm3_residual_diagonal to f := comp2 (M1 @ x) @ (iter m' (hx x)) *)
        set (f := comp2 (M1 @ x) @ (iter m' (hx x))).
        pose proof (hm3_residual_diagonal f) as Hres.
        cbn in Hres.
        assert (Hdiag : diag f = x).
        {
          transitivity (Y @ (K @ x)); [| apply Y_const].
          unfold diag.
          apply Y_ext. intro z.
          unfold f. rewrite W0_law, comp2_law, K_law.
          apply H3_head.
        }
        rewrite Hdiag in Hres.
        transitivity (Y @ (B0 @ (f @ x) @ (W0 @ (M3 @ x)))); [| symmetry; exact Hres].
        apply Y_ext. intro z.
        unfold f.
        rewrite !B0_law, W0_law, comp2_law, iter_hx_fix_x, iter_succ.
        change (M2 @ x @ (hx x @ (iter m' (hx x) @ z)) @ (hx x @ (iter m' (hx x) @ z)) =
                M1 @ x @ x @ (iter m' (hx x) @ (hx x @ z))).
        rewrite iter_comm.
        symmetry. apply H3_step1.
    Qed.

    Theorem hm3_h_power_collapse :
      forall k x, 2 <= k -> Y @ (iter k (hx x)) = x.
    Proof.
      intros k x Hk.
      destruct k as [| [| m]]; [lia | lia |].
      (* k = m + 2: apply hm3_residual_diagonal to f := comp2 (M2 @ x) @ (iter m (hx x)) *)
      set (f := comp2 (M2 @ x) @ (iter m (hx x))).
      pose proof (hm3_residual_diagonal f) as Hres.
      cbn in Hres.
      assert (Hdiag : diag f = x).
      {
        transitivity (Y @ (B0 @ (W0 @ (M2 @ x)) @ (iter m (hx x)))); [| apply hm3_red_m_collapse].
        unfold diag.
        apply Y_ext. intro z.
        unfold f. rewrite W0_law, comp2_law, B0_law, W0_law.
        reflexivity.
      }
      rewrite Hdiag in Hres.
      transitivity (Y @ (B0 @ (f @ x) @ (W0 @ (M3 @ x)))); [| symmetry; exact Hres].
      apply Y_ext. intro z.
      unfold f.
      rewrite iter_succ, iter_succ, B0_law, comp2_law, iter_hx_fix_x.
      change (hx x @ (hx x @ (iter m (hx x) @ z)) =
              M2 @ x @ x @ (iter m (hx x) @ (hx x @ z))).
      rewrite iter_comm, H3_step2, hx_eval.
      reflexivity.
    Qed.

    (* 4d. Residual Rolling Rules (Roll-1) and (Roll-2) *)
    Theorem hm3_residual_rolling_1 :
      forall f g : U,
        let A := Y @ (B0 @ f @ g) in
        A = f @ (Y @ (B0 @ g @ (B0 @ (W0 @ (M3 @ A)) @ f))).
    Proof.
      intros f g.
      (* F(a, b) = Y (\u. f (g (M1 u a b)))
         G(a, b) = f (Y (\y. g (M2 a b (f y)))) *)
      set (kF := B0 @ Y @ (B0 @ (B0 @ f @ g))).
      set (F := map2 kF (arg1 M1)).
      set (kG := B0 @ f @ (B0 @ Y @ (B0 @ (B0 @ g) @ (C0 @ B0 @ f)))).
      set (G := map2 kG M2).

      assert (HFeval : forall a b, F @ a @ b = Y @ (B0 @ (B0 @ f @ g) @ (arg1 M1 @ a @ b))).
      { intros a b. unfold F, kF. rewrite map2_law, !B0_law. reflexivity. }
      assert (HGeval : forall a b, G @ a @ b = f @ (Y @ (B0 @ g @ (B0 @ (M2 @ a @ b) @ f)))).
      {
        intros a b. unfold G, kG. rewrite map2_law, !B0_law.
        f_equal. apply Y_ext. intro y.
        rewrite !B0_law, C0_law, !B0_law. reflexivity.
      }

      destruct (bekic_mutual_fixpoint F G) as [A [B [HA HB]]].

      assert (HAB : A = B).
      {
        assert (HAu : A = f @ (g @ (M1 @ A @ A @ B))).
        {
          rewrite HA at 1. rewrite HFeval.
          rewrite Y_law at 1.
          rewrite !B0_law, arg1_law.
          rewrite <- HFeval, <- HA.
          reflexivity.
        }
        assert (HBu : B = f @ (g @ (M2 @ A @ B @ B))).
        {
          rewrite HB at 1. rewrite HGeval.
          rewrite Y_law at 1.
          rewrite !B0_law.
          rewrite <- HGeval, <- HB.
          reflexivity.
        }
        rewrite HAu at 1. rewrite H3_step1. symmetry. exact HBu.
      }

      assert (Hleft : Y @ (B0 @ f @ g) = A).
      {
        rewrite HA, HFeval, <- HAB.
        apply Y_ext. intro u.
        rewrite !B0_law, arg1_law, H3_head. reflexivity.
      }
      cbn.
      rewrite Hleft.
      rewrite HAB at 1.
      rewrite HB, HGeval, <- HAB.
      f_equal.
      apply Y_ext. intro y.
      rewrite !B0_law, W0_law, H3_step2.
      reflexivity.
    Qed.

    Theorem hm3_residual_rolling_2 :
      forall f g : U,
        let D := f @ (Y @ (B0 @ g @ f)) in
        D = Y @ (B0 @ (B0 @ f @ g) @ (C0 @ (W0 @ M1) @ D)).
    Proof.
      intros f g.
      (* F(a, b) = Y (\u. f (g (M2 u a b)))
         G(a, b) = f (Y (\y. g (M3 a b (f y)))) *)
      set (kF := B0 @ Y @ (B0 @ (B0 @ f @ g))).
      set (F := map2 kF (arg1 M2)).
      set (kG := B0 @ f @ (B0 @ Y @ (B0 @ (B0 @ g) @ (C0 @ B0 @ f)))).
      set (G := map2 kG M3).

      assert (HFeval : forall a b, F @ a @ b = Y @ (B0 @ (B0 @ f @ g) @ (arg1 M2 @ a @ b))).
      { intros a b. unfold F, kF. rewrite map2_law, !B0_law. reflexivity. }
      assert (HGeval : forall a b, G @ a @ b = f @ (Y @ (B0 @ g @ (B0 @ (M3 @ a @ b) @ f)))).
      {
        intros a b. unfold G, kG. rewrite map2_law, !B0_law.
        f_equal. apply Y_ext. intro y.
        rewrite !B0_law, C0_law, !B0_law. reflexivity.
      }

      destruct (bekic_mutual_fixpoint F G) as [A [B [HA HB]]].

      assert (HAB : A = B).
      {
        assert (HAu : A = f @ (g @ (M2 @ A @ A @ B))).
        {
          rewrite HA at 1. rewrite HFeval.
          rewrite Y_law at 1.
          rewrite !B0_law, arg1_law.
          rewrite <- HFeval, <- HA.
          reflexivity.
        }
        assert (HBu : B = f @ (g @ (M3 @ A @ B @ B))).
        {
          rewrite HB at 1. rewrite HGeval.
          rewrite Y_law at 1.
          rewrite !B0_law.
          rewrite <- HGeval, <- HB.
          reflexivity.
        }
        rewrite HAu at 1. rewrite H3_step2. symmetry. exact HBu.
      }

      assert (Hright : B = f @ (Y @ (B0 @ g @ f))).
      {
        rewrite HB, HGeval, <- HAB.
        f_equal.
        apply Y_ext. intro y.
        rewrite !B0_law, H3_last. reflexivity.
      }
      cbn.
      rewrite <- Hright.
      rewrite <- HAB at 1.
      rewrite HA, HFeval, <- HAB.
      apply Y_ext. intro u.
      rewrite !B0_law, arg1_law, C0_law, W0_law.
      rewrite <- H3_step1.
      reflexivity.
    Qed.

  End Order3NewResults.

  (* ================================================================== *)
  (* 5. Self-Dual Reduction of Order-3 Chain (Only ONE selector!)       *)
  (* ================================================================== *)

  Section SelfDualOrder3.
    Variables M1 M2 : U.
    Hypothesis SD_sel  : forall x y, M1 @ x @ y @ y = x.
    Hypothesis SD_step : forall x y, M1 @ x @ x @ y = M2 @ x @ y @ y.
    Hypothesis SD_sym  : forall x y z, M2 @ x @ y @ z = M2 @ z @ y @ x.

    (* M3 x y z := M1 z y x, built internally from M1, B0, C0 *)
    Definition M3_dual : U := C0 @ (B0 @ C0 @ (C0 @ M1)).

    Lemma M3_dual_eval : forall x y z, M3_dual @ x @ y @ z = M1 @ z @ y @ x.
    Proof.
      intros x y z.
      unfold M3_dual.
      rewrite C0_law, B0_law, C0_law, C0_law.
      reflexivity.
    Qed.

    Theorem self_dual_is_order3_chain :
      (forall x y, M1 @ x @ y @ y = x) /\
      (forall x y, M1 @ x @ x @ y = M2 @ x @ y @ y) /\
      (forall x y, M2 @ x @ x @ y = M3_dual @ x @ y @ y) /\
      (forall x y, M3_dual @ x @ x @ y = y).
    Proof.
      repeat split; intros x y.
      - apply SD_sel.
      - apply SD_step.
      - rewrite M3_dual_eval, SD_sym. symmetry. apply SD_step.
      - rewrite M3_dual_eval. apply SD_sel.
    Qed.
  End SelfDualOrder3.

End LambdaTheoryCore.

Print Assumptions hm1_inconsistent.
Print Assumptions hm2_inconsistent.
Print Assumptions selector_T3_d3_equals_x.
Print Assumptions diagonal_kills_all_hm.
Print Assumptions hm3_h_power_collapse.
Print Assumptions hm3_residual_rolling_1.
Print Assumptions hm3_residual_rolling_2.
Print Assumptions self_dual_is_order3_chain.
