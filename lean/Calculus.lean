-- Untyped lambda calculus with fixpoints
-- Minimal formalization for studying equation sets

-- Type classes for the calculus operations

-- Application
class HasApp (α : Type u) where
  app : α → α → α

-- Mu combinator with morphism/extensionality property
class HasMu (α : Type u) where
  mu : (α → α) → α
  mu_unfold : ∀ f, mu f = f (mu f)
  -- μ-morphism: if f and g are extensionally equal, so are their fixpoints
  mu_morphism : ∀ {f g : α → α}, (∀ x, f x = g x) → mu f = mu g

-- Functional extensionality
class HasFunext (α : Type u) where
  funext : ∀ {f g : α → α}, (∀ x, f x = g x) → f = g

-- Mutual fixpoint
class HasMutualFixpoint (α : Type u) where
  mutual_fixpoint : ∀ {F G : α → α → α},
    ∃ A B : α, A = F A B ∧ B = G A B

-- Equation set axioms for order n
structure EqSetAxioms {Tm : Type u} [HasApp Tm] [HasMu Tm] [HasFunext Tm] [HasMutualFixpoint Tm] (n : Nat) where
  -- Operators M_0, ..., M_{n-1}
  M : Nat → Tm → Tm → Tm → Tm
  
  -- Head: M 0 x y y = x
  head : ∀ x y, M 0 x y y = x
  
  -- Step: M i x x y = M (i+1) x y y (for i < n-1)
  step : ∀ i, i < n - 1 → ∀ x y, M i x x y = M (i+1) x y y
  
  -- Last: M (n-1) x x y = y
  last : ∀ x y, M (n-1) x x y = y

-- Helper: function application
-- This matches the paper's notation where Mi[k] M x y z means ((M k) x) y z, i.e., (apply (apply (M k x) y) z)
def Mi {Tm : Type u} [HasApp Tm] (k : Nat) (M : Nat → Tm → Tm → Tm → Tm) (x y z : Tm) : Tm :=
  -- M k : Tm → Tm → Tm → Tm
  -- M k x : Tm → Tm → Tm
  -- (M k) x y : Tm → Tm
  -- ((M k) x) y z : Tm
  (M k) x y z

-- Main results: the conjectured inconsistency theorems

-- n=1 case: Mal'cev condition (proven in the paper)
theorem n1_inconsistency (Tm : Type u) [HasApp Tm] [HasMu Tm] [HasFunext Tm] [HasMutualFixpoint Tm]
    (E : @EqSetAxioms Tm _ _ _ _ 1) :
    ∀ x, @HasMu.mu Tm _ (fun z => z) = x := by
  sorry

-- n=2 case: Requires diagonal lemma (proven in the paper)
theorem n2_inconsistency (Tm : Type u) [HasApp Tm] [HasMu Tm] [HasFunext Tm] [HasMutualFixpoint Tm]
    (E : @EqSetAxioms Tm _ _ _ _ 2) :
    ∀ x, @HasMu.mu Tm _ (fun z => z) = x := by
  sorry

-- n≥3 case: The conjecture
-- The paper identifies "penultimate-to-last bridge circularity" as the obstruction
-- to extending the proof technique from n=1,2 to n≥3
theorem n_ge_3_inconsistency (Tm : Type u) [HasApp Tm] [HasMu Tm] [HasFunext Tm] [HasMutualFixpoint Tm]
    (n : Nat) (hn : n ≥ 3)
    (E : @EqSetAxioms Tm _ _ _ _ n) :
    ∀ x, @HasMu.mu Tm _ (fun z => z) = x := by
  -- This is the main conjecture: we don't have a proof yet
  -- The paper shows that the standard proof technique (bridge operators) fails
  -- at the final step due to circularity
  sorry

-- Now let's try to formalize the obstruction itself
-- The obstruction is that for the LAST bridge (from M_{n-2} to identity),
-- we cannot construct an operator J satisfying both required properties

-- For a bridge operator O_k (connecting M_k to M_{k+1}):
-- Property 1: O_k(x, y, y) = M_k(x, y, y)
-- Property 2: O_k(x, x, z) = M_{k+1}(x, z, z)

-- For k < n-2, we can construct such an O_k using M_{n-1} (the "last" operator)
-- For k = n-2 (the penultimate-to-last bridge), we get stuck

-- Let's try to state the bridge operator properties axiomatically:

-- Bridge operator for connecting M_k to M_{k+1}
-- Uses the "last" operator (M_{n-1}) to complete the bridge
def bridge_op {Tm : Type u} [HasApp Tm] [HasFunext Tm] (n k : Nat) (M : Nat → Tm → Tm → Tm → Tm) (x y z : Tm) : Tm :=
  Mi n M (Mi k M x y z) (Mi k M x y z) z

-- Property 1: O_k(x, y, y) = M_k(x, y, y)
-- This should hold for any k ≤ n-2 and any x, y
theorem bridge_op_head {Tm : Type u} [HasApp Tm] [HasFunext Tm] (n k : Nat) (M : Nat → Tm → Tm → Tm → Tm)
    (has_last : ∀ (a y : Tm), Mi n M a a y = y) (x y : Tm) :
    bridge_op n k M x y y = Mi k M x y y := by
  sorry

-- Property 2: O_k(x, x, z) = M_{k+1}(x, z, z)
-- This should hold for any k < n-2 and any x, z
theorem bridge_op_step {Tm : Type u} [HasApp Tm] [HasFunext Tm] (n k : Nat) (M : Nat → Tm → Tm → Tm → Tm)
    (has_step : ∀ i < n-1, ∀ (x y : Tm), Mi i M x x y = Mi (i+1) M x y y)
    (has_last : ∀ (a y : Tm), Mi n M a a y = y)
    (k_bound : k < n-2) (x z : Tm) :
    bridge_op n k M x x z = Mi (k+1) M x z z := by
  sorry

-- The OBSTRUCTION: For k = n-2, we cannot satisfy both properties simultaneously!
-- Specifically, if we try to apply the same construction:
-- J(x, y, z) = bridge_op n (n-2) M x y z
-- Then property 2 fails because:
-- J(x, x, z) = M_{n-2}(x, x, M_{n-1}(M_{n-2}(x, x, z), M_{n-2}(x, x, z), z))
--             = M_{n-2}(x, x, M_{n-2}(x, x, z))  (by last, but last only works when first two args are equal... they are!)
--             = M_{n-3}(x, z, z)  (by step... but we need M_{n-1} here!)
--
-- More precisely, by step with i = n-2:
-- M_{n-2}(x, x, z) = M_{n-1}(x, z, z)
--
-- So: J(x, x, z) = M_{n-1}(x, M_{n-1}(x, z, z), M_{n-1}(x, z, z))
--                = M_{n-1}(x, M_{n-2}(x, x, z), M_{n-2}(x, x, z))  (by step again)
--                = ... (eventually we get stuck in a loop)
--
-- The key issue is that with k = n-2:
-- 1. bridge_op_step requires k < n-2, which fails
-- 2. So we cannot even state that property 2 holds!

theorem bridge_op_obstruction (Tm : Type u) [HasApp Tm] [HasFunext Tm] (n : Nat) (M : Nat → Tm → Tm → Tm → Tm)
    (hn : n ≥ 3)
    (has_step : ∀ i < n-1, ∀ (x y : Tm), Mi i M x x y = Mi (i+1) M x y y)
    (has_last : ∀ (x y : Tm), Mi (n-1) M x x y = y) :
    ¬∃ J : Tm → Tm → Tm → Tm,
       (∀ (x y : Tm), J x y y = Mi (n-2) M x y y) ∧
       (∀ (x z : Tm), J x x z = z) := by
  -- Suppose such a J exists
  intro ⟨J, h1, h2⟩
  
  -- Then for any x, z:
  -- J x x z = z  (by h2)
  -- J x x z = Mi (n-2) x x z  (by h1)
  -- So: Mi (n-2) x x z = z
  
  -- The key insight from the paper: this would require x = z,
  -- which is what we're trying to prove!
  -- Specifically, by step with i = n-2:
  --   Mi (n-2) x x z = Mi (n-1) x z z
  -- By last:
  --   Mi (n-1) x x w = w for any w, but we have Mi (n-1) x z z, not Mi (n-1) x x w
  -- So we CAN'T directly apply last.
  -- The paper shows this leads to a circular dependency.
  
  sorry

-- Residual diagonal lemma for n=3
-- 
-- CONJECTURE: μx. f(x,x) = μz. f(A, M₂(A, z, z)) where A = μx. f(x,x)
-- 
-- This would extend the n=2 proof technique to n=3.
-- However, the bridge_op_obstruction theorem suggests this is NOT provable!
-- 
-- The key issue: We need to construct an operator J such that:
--   J(A, z, z) correctly "bridges" the gap from M_1 to identity
-- 
-- Pattern #6 from Z3 explores: J = M₀(M₁(A, z, μw. M₂(w, z, z)), A, z)
-- But we haven't successfully proven the residual lemma with this J.
theorem residual_lemma_n3 (Tm : Type u) [HasApp Tm] [HasMu Tm] [HasFunext Tm]
    (E : @EqSetAxioms Tm _ _ _ _ 3)
    (f : Tm → Tm → Tm) :
    @HasMu.mu Tm _ (fun x => f x x) = 
    @HasMu.mu Tm _ (fun z => f (@HasMu.mu Tm _ (fun x => f x x)) (E.M 2 (@HasMu.mu Tm _ (fun x => f x x)) z z)) := by
  -- NOTE: This is a CONJECTURE, not yet proven!
  -- The obstruction theorem suggests this cannot be proven from the current axioms.
  -- 
  -- To prove this, we would need to show:
  --   A = μz. f(A, M₂(A, z, z)) where A = μx. f(x, x)
  --
  -- This reduces to needing: M₂(A, B, B) = A where B = μz. f(A, M₂(A, z, z))
  -- But M₂(A, B, B) is not determined by the current axioms!
  --
  -- The paper's "obstruction" shows we cannot construct a bridge operator J
  -- satisfying both required properties, suggesting this approach may not work.
  
  sorry
