% Model-search benchmark: explicitly force failure of the endpoint component
% equality for coupled_100.

include('atp/n3_core_axioms.p').

fof(b_post_bridge, axiom,
    b = f(m2(b,c,m3(b,c,b)),m2(b,c,m3(b,c,c)))).

fof(c_post_bridge, axiom,
    c = f(m2(b,m3(c,b,b),c),m2(b,c,m3(b,c,b)))).

fof(not_endpoint_component, axiom,
    m2(b,c,m3(b,c,c)) != m2(b,m3(c,b,b),c)).