-- Simple test to verify the Lean files compile
import Calculus
import J_ResidualConstruction

-- If this compiles, our basic structure is correct
example {Tm : Type*} [HasApp Tm] [HasMu Tm] [HasFunext Tm] [HasMutualFixpoint Tm]
    (E : EqSetAxioms 3) : True := by
  trivial
