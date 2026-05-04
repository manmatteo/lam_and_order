% One-sided strengthening: only assume the second inner collapse.

include('atp/n3_core_axioms.p').

fof(b_post_bridge, axiom,
    b = f(m2(b,c,m3(b,c,b)),m2(b,c,m3(b,c,c)))).

fof(c_post_bridge, axiom,
    c = f(m2(b,c,m3(b,c,b)),m2(b,m3(c,b,c),b))).

fof(inner_c_fixed, axiom,
    m3(c,b,c) = c).

fof(right_component_goal, conjecture,
    m2(b,c,m3(b,c,c)) = m2(b,m3(c,b,c),b)).