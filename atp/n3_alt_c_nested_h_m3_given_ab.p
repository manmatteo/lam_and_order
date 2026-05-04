% More aggressive H-stage candidate from the hybrid family in notes:
%   H(a,b,c) = mu y. mu z. f(m3(a,m3(y,y,z),y), m3(a,m3(y,y,z),z))
% A closed witness-level diagonal snapshot is obtained by unfolding both mus at c:
%   c = f(m3(b,m3(c,c,c),c), m3(b,m3(c,c,c),c))
% together with b = f(b,b).

include('atp/n3_core_axioms.p').

fof(b_fixed, axiom,
    b = f(b,b)).

fof(c_nested_h_m3, axiom,
    c = f(m3(b,m3(c,c,c),c),m3(b,m3(c,c,c),c))).

fof(bridge_to_c_nested_h_m3, conjecture,
    b = c).