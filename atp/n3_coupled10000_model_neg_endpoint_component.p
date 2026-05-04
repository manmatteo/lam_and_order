% Model-search benchmark: explicitly force failure of the endpoint component
% equality for coupled_10000.

include('atp/n3_core_axioms.p').

fof(b_post_bridge, axiom,
    b = f(m2(b,c,m3(c,b,c)),m2(b,m3(b,c,c),b))).

fof(c_post_bridge, axiom,
    c = f(m2(b,m3(c,b,c),b),m2(b,m3(c,b,b),c))).

fof(not_endpoint_component, axiom,
    m2(b,c,m3(c,b,c)) != m2(b,m3(c,b,b),c)).