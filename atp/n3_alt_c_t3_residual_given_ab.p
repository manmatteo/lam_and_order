% Nonlocal C witness inspired by the T3 residual equation
%   T3 x x = mu z. m2(x,T3 x x,m3(T3 x x,z,z)).
% Use a first-order witness t satisfying t = m2(b,t,m3(t,t,t)), then test c=f(t,t).

include('atp/n3_core_axioms.p').

fof(b_fixed, axiom,
    b = f(b,b)).

fof(t3_residual_like, axiom,
    t = m2(b,t,m3(t,t,t))).

fof(c_from_t3_residual, axiom,
    c = f(t,t)).

fof(bridge_to_c_t3_residual, conjecture,
    b = c).