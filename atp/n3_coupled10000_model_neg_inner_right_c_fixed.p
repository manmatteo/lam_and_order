% Model-search benchmark: force failure of the second endpoint-collapse
% principle for coupled_10000.

include('atp/n3_core_axioms.p').

fof(b_post_bridge, axiom,
    b = f(m2(b,c,m3(c,b,c)),m2(b,m3(b,c,c),b))).

fof(c_post_bridge, axiom,
    c = f(m2(b,m3(c,b,c),b),m2(b,m3(c,b,b),c))).

fof(not_inner_right_c_fixed, axiom,
    m3(c,b,b) != c).