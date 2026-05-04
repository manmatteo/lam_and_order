% THF factorization: use the already isolated c-shape fixed-point facts for b
% and c, plus c-shape uniqueness, to prove b = c directly.

thf(tm_type, type, tm: $tType).

thf(m3_type, type, m3: tm > tm > tm > tm).
thf(f_type, type, f: tm > tm > tm).
thf(a_type, type, a: tm).
thf(b_type, type, b: tm).
thf(c_type, type, c: tm).

thf(first_bridge_as_axiom, axiom,
    a = b).

thf(b_cshape_fixed, axiom,
    b = (f @ (m3 @ a @ b @ b) @ (m3 @ a @ b @ b))).

thf(c_cshape_fixed, axiom,
    c = (f @ (m3 @ a @ b @ c) @ (m3 @ a @ b @ c))).

thf(cshape_uniqueness, axiom,
    ! [X:tm, Y:tm] :
      (((X = (f @ (m3 @ a @ b @ X) @ (m3 @ a @ b @ X)))
       & (Y = (f @ (m3 @ a @ b @ Y) @ (m3 @ a @ b @ Y))))
       => (X = Y))).

thf(bc_with_cshape_uniqueness, conjecture,
    b = c).