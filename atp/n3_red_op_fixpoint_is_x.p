% Benchmark A: Does the chain axioms + red_op fixed-point property force r(x) = x?
%
% In Coq, head_residual_n3 proves: x = mu z. red_op(x,z)
% This uses mu semantics: the fixed point of z -> red_op(x,z) IS x.
%
% Here we test the FOF shadow: given r(x) satisfying the fixed-point
% equation r(x) = red_op(x, r(x)), do the chain axioms alone force r(x) = x?
%
% Expected: CounterSatisfiable (the mu semantics carries information
% beyond what the algebraic axioms capture).

fof(chain_head, axiom, ![X,Y] : m1(X,Y,Y) = X).
fof(chain_step1, axiom, ![X,Y] : m1(X,X,Y) = m2(X,Y,Y)).
fof(chain_step2, axiom, ![X,Y] : m2(X,X,Y) = m3(X,Y,Y)).
fof(chain_last, axiom, ![X,Y] : m3(X,X,Y) = Y).

% r(x) is a fixed point of z -> red_op(x,z) = m2(x, m3(x,z,z), m3(x,z,z))
fof(red_op_fixpoint, axiom,
  ![X] : r(X) = m2(X, m3(X, r(X), r(X)), m3(X, r(X), r(X)))).

fof(goal, conjecture, ![X] : r(X) = X).
