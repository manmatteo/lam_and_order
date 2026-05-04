% Auto-generated from scripts/post_bridge_coupling_search.py: coupled_10005
% Post-bridge screening benchmark with A=B already substituted.

include('atp/n3_core_axioms.p').

fof(b_post_bridge, axiom,
    b = f(m2(b,c,m3(c,b,c)),m2(b,m3(b,c,c),b))).

fof(c_post_bridge, axiom,
    c = f(m2(b,m3(c,b,c),c),m2(b,c,m3(c,b,c)))).

fof(coupling_candidate_goal, conjecture,
    b = c).
