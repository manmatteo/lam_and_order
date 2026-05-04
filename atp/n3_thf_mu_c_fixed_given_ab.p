% THF sublemma: after the first bridge a = b, the c-witness reduces to a
% diagonal fixed point of f.

thf(tm_type, type, tm: $tType).

thf(m1_type, type, m1: tm > tm > tm > tm).
thf(m2_type, type, m2: tm > tm > tm > tm).
thf(m3_type, type, m3: tm > tm > tm > tm).
thf(f_type, type, f: tm > tm > tm).
thf(a_type, type, a: tm).
thf(b_type, type, b: tm).
thf(c_type, type, c: tm).

thf(eq_head, axiom,
    ! [X:tm, Y:tm] : ((m1 @ X @ Y @ Y) = X)).

thf(eq_step_1, axiom,
    ! [X:tm, Y:tm] : ((m1 @ X @ X @ Y) = (m2 @ X @ Y @ Y))).

thf(eq_step_2, axiom,
    ! [X:tm, Y:tm] : ((m2 @ X @ X @ Y) = (m3 @ X @ Y @ Y))).

thf(eq_last, axiom,
    ! [X:tm, Y:tm] : ((m3 @ X @ X @ Y) = Y)).

thf(c_witness, axiom,
    c = (f @ (m3 @ a @ b @ c) @ (m3 @ a @ b @ c))).

thf(first_bridge_as_axiom, axiom,
    a = b).

thf(c_diagonal_fixed, conjecture,
    c = (f @ c @ c)).