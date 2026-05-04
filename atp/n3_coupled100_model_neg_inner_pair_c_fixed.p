% Model-search benchmark: keep coupled_100 and explicitly negate the two-inner
% endpoint-collapse trigger.

include('atp/n3_core_axioms.p').

fof(b_post_bridge, axiom,
    b = f(m2(b,c,m3(b,c,b)),m2(b,c,m3(b,c,c)))).

fof(c_post_bridge, axiom,
    c = f(m2(b,m3(c,b,b),c),m2(b,c,m3(b,c,b)))).

fof(not_both_inner_c_collapses, axiom,
    ~((m3(b,c,c) = c) & (m3(c,b,b) = c))).