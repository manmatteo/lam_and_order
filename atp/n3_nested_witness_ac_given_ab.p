% Second-bridge benchmark for the closed nested witness equations.
%
% We assert the first bridge a = b and ask whether the c-witness is forced to
% coincide with a. If this is counter-satisfiable, then the remaining obstacle
% persists even after the first bridge is established.

include('atp/n3_core_axioms.p').

fof(a_witness, axiom,
    a = f(m1(m2(a,a,a),m2(a,a,a),b),
          m1(m2(a,a,a),m2(a,a,a),b))).

fof(b_witness, axiom,
    b = f(m2(a,m3(b,b,b),m3(b,b,b)),
          m2(a,m3(b,b,b),m3(b,b,b)))).

fof(c_witness, axiom,
    c = f(m3(a,b,c),m3(a,b,c))).

fof(first_bridge_as_axiom, axiom,
    a = b).

fof(second_bridge, conjecture,
    a = c).