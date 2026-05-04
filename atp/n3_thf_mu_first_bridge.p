% Higher-order Vampire benchmark using the full mu axiom directly.
% This is the realistic stepping stone before any attempt at a full-system
% contradiction: keep the order-3 equations first-order, but let the witness
% equations be defined through mu rather than pre-unfolded by hand.

thf(tm_type, type, tm: $tType).

thf(m1_type, type, m1: tm > tm > tm > tm).
thf(m2_type, type, m2: tm > tm > tm > tm).
thf(m3_type, type, m3: tm > tm > tm > tm).
thf(mu_type, type, mu: (tm > tm) > tm).
thf(f_type, type, f: tm > tm > tm).
thf(a_type, type, a: tm).
thf(b_type, type, b: tm).

thf(eq_head, axiom,
    ! [X:tm, Y:tm] : ((m1 @ X @ Y @ Y) = X)).

thf(eq_step_1, axiom,
    ! [X:tm, Y:tm] : ((m1 @ X @ X @ Y) = (m2 @ X @ Y @ Y))).

thf(eq_step_2, axiom,
    ! [X:tm, Y:tm] : ((m2 @ X @ X @ Y) = (m3 @ X @ Y @ Y))).

thf(eq_last, axiom,
    ! [X:tm, Y:tm] : ((m3 @ X @ X @ Y) = Y)).

thf(mu_def, axiom,
    ! [F: tm > tm] : ((mu @ F) = (F @ (mu @ F)))).

thf(a_witness, axiom,
    a =
      (mu @ (^ [X:tm] :
        (f @ (m1 @ (m2 @ X @ X @ a) @ (m2 @ X @ X @ a) @ b)
            @ (m1 @ (m2 @ X @ X @ a) @ (m2 @ X @ X @ a) @ b))))).

thf(b_witness, axiom,
    b =
      (mu @ (^ [Y:tm] :
        (mu @ (^ [Z:tm] :
          (f @ (m2 @ a @ (m3 @ Y @ Y @ Z) @ (m3 @ Y @ Y @ Z))
              @ (m2 @ a @ (m3 @ Y @ Y @ Z) @ (m3 @ Y @ Y @ Z)))))))).

thf(first_bridge, conjecture,
    a = b).