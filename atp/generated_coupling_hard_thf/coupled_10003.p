% Auto-generated THF hard-frontier benchmark: coupled_10003
thf(obj_type, type, obj: $tType).
thf(f_type, type, f: obj > obj > obj).
thf(m1_type, type, m1: obj > obj > obj > obj).
thf(m2_type, type, m2: obj > obj > obj > obj).
thf(m3_type, type, m3: obj > obj > obj > obj).
thf(b_type, type, b: obj).
thf(c_type, type, c: obj).

thf(eq_head, axiom, ! [X:obj, Y:obj] : ((m1 @ X @ Y @ Y) = X)).
thf(eq_step_1, axiom, ! [X:obj, Y:obj] : ((m1 @ X @ X @ Y) = (m2 @ X @ Y @ Y))).
thf(eq_step_2, axiom, ! [X:obj, Y:obj] : ((m2 @ X @ X @ Y) = (m3 @ X @ Y @ Y))).
thf(eq_last, axiom, ! [X:obj, Y:obj] : ((m3 @ X @ X @ Y) = Y)).

thf(b_post_bridge, axiom,
    b = (f @ (m2 @ b @ c @ (m3 @ c @ b @ c)) @ (m2 @ b @ (m3 @ b @ c @ c) @ b))).

thf(c_post_bridge, axiom,
    c = (f @ (m2 @ b @ (m3 @ c @ b @ c) @ c) @ (m2 @ b @ c @ (m3 @ b @ c @ c)))).

thf(coupling_candidate_goal, conjecture,
    b = c).
