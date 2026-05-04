% Model-search benchmark: keep the raw coupled_10 post-bridge equations and
% explicitly negate the two-inner-collapse trigger.

include('atp/n3_core_axioms.p').

fof(b_post_bridge, axiom,
    b = f(m2(b,c,m3(b,c,b)),m2(b,c,m3(b,c,c)))).

fof(c_post_bridge, axiom,
    c = f(m2(b,c,m3(b,c,b)),m2(b,m3(c,b,c),b))).

fof(not_both_inner_collapses, axiom,
    ~((m3(b,c,c) = b) & (m3(c,b,c) = c))).
