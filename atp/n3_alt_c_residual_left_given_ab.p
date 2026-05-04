% Symmetric alternative C witness inspired by residual_diagonal_from_M3_sym:
%   C = mu z. f(m3(A,z,z), A)
% After one unfold and using A=B, the witness-level snapshot is:
%   b = f(b,b)
%   c = f(m3(b,c,c),b)

include('atp/n3_core_axioms.p').

fof(b_fixed, axiom,
    b = f(b,b)).

fof(c_residual_left, axiom,
    c = f(m3(b,c,c),b)).

fof(bridge_to_c_residual_left, conjecture,
    b = c).