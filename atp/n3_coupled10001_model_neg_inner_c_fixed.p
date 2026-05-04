% Model-search benchmark: force failure of the single inner-collapse principle
% that would already close the endpoint equality for coupled_10001.

include('atp/n3_core_axioms.p').

fof(b_post_bridge, axiom,
    b = f(m2(b,c,m3(c,b,c)),m2(b,m3(b,c,c),b))).

fof(c_post_bridge, axiom,
    c = f(m2(b,m3(c,b,c),b),m2(b,m3(c,b,c),c))).

fof(not_inner_c_fixed, axiom,
    m3(c,b,c) != c).