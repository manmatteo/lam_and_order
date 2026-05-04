% First-bridge benchmark extracted from the closed nested witness equations in
% theories/Inconsistency_N3_Nested.v.
%
% Witness equations:
%   A = mu x. f(m1(m2(x,x,A),m2(x,x,A),B), m1(m2(x,x,A),m2(x,x,A),B))
%   B = mu y. mu z. f(m2(A,m3(y,y,z),m3(y,y,z)), m2(A,m3(y,y,z),m3(y,y,z)))
%
% After one outer unfold for A and two unfolds for B, this gives the
% first-order snapshot below. The conjecture A = B should be derivable from the
% n=3 equation-set axioms alone.

include('atp/n3_core_axioms.p').

fof(a_witness, axiom,
    a = f(m1(m2(a,a,a),m2(a,a,a),b),
          m1(m2(a,a,a),m2(a,a,a),b))).

fof(b_witness, axiom,
    b = f(m2(a,m3(b,b,b),m3(b,b,b)),
          m2(a,m3(b,b,b),m3(b,b,b)))).

fof(first_bridge, conjecture,
    a = b).