% Nonlocal C witness inspired by T3 x x = mu z. m2(x,z,z).
% Introduce a witness t with t = m2(b,t,t), then test C = f(t,t).

include('atp/n3_core_axioms.p').

fof(b_fixed, axiom,
    b = f(b,b)).

fof(t3_like, axiom,
    t = m2(b,t,t)).

fof(c_from_t3_diag, axiom,
    c = f(t,t)).

fof(bridge_to_c_t3_diag, conjecture,
    b = c).