% Benchmark D: Chain + fixed-point property + head_residual → triviality?
%
% This encodes the FULL Coq reduction in FOF:
% - r(x) is a fixed point of red_op(x,-)
% - r(x) = x  (the head_residual, which comes from mu semantics)
% - red_op collapse: r(x) = omega
%
% Together these should trivially give x = omega.
% This is a sanity check that the Coq chain is correctly captured.

fof(chain_head, axiom, ![X,Y] : m1(X,Y,Y) = X).
fof(chain_step1, axiom, ![X,Y] : m1(X,X,Y) = m2(X,Y,Y)).
fof(chain_step2, axiom, ![X,Y] : m2(X,X,Y) = m3(X,Y,Y)).
fof(chain_last, axiom, ![X,Y] : m3(X,X,Y) = Y).

% The fixed-point property
fof(red_op_fixpoint, axiom,
  ![X] : r(X) = m2(X, m3(X, r(X), r(X)), m3(X, r(X), r(X)))).

% The head_residual: the fixed point IS x (from mu semantics)
fof(head_residual, axiom, ![X] : r(X) = X).

% The red_op collapse: the fixed point is also omega
fof(red_op_collapse, axiom, ![X] : r(X) = omega).

fof(goal, conjecture, ![X] : X = omega).
