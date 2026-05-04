% Benchmark B: Does the red_op collapse (pure algebraic form) force triviality?
%
% In Coq, the red_op collapse is: forall x, mu z. red_op(x,z) = mu z. z
% Combined with head_residual (x = mu z. red_op(x,z)), this gives x = mu z. z.
%
% The pure algebraic form of the collapse is:
%   forall x, m2(x, m3(x, omega, omega), m3(x, omega, omega)) = omega
% where omega represents mu z. z (the fixed point of identity).
%
% Without head_residual (which requires mu semantics), does this alone
% force all elements to equal omega?
%
% Expected: CounterSatisfiable (the algebraic collapse without mu
% semantics does not force triviality).

fof(chain_head, axiom, ![X,Y] : m1(X,Y,Y) = X).
fof(chain_step1, axiom, ![X,Y] : m1(X,X,Y) = m2(X,Y,Y)).
fof(chain_step2, axiom, ![X,Y] : m2(X,X,Y) = m3(X,Y,Y)).
fof(chain_last, axiom, ![X,Y] : m3(X,X,Y) = Y).

% The red_op collapse in algebraic form
fof(red_op_collapse, axiom,
  ![X] : m2(X, m3(X, omega, omega), m3(X, omega, omega)) = omega).

fof(goal, conjecture, ![X] : X = omega).
