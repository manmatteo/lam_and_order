% Alternative C witness inspired by residual_diagonal_from_M3:
%   C = mu z. f(A, m3(A,z,z))
% After one unfold and using A=B, the witness-level snapshot is:
%   b = f(b,b)
%   c = f(b,m3(b,c,c))

include('atp/n3_core_axioms.p').

fof(b_fixed, axiom,
    b = f(b,b)).

fof(c_residual_right, axiom,
    c = f(b,m3(b,c,c))).

fof(bridge_to_c_residual_right, conjecture,
    b = c).