-- Attempt to prove the residual lemma for n=3

-- The paper mentions (but doesn't fully prove) a "residual diagonal lemma"
-- for n ≥ 3:
--   μx. f(x,x) = μz. f(A, M_2(A, res(z), z))
-- where A = μx. f(x,x) and res(z) is some residual term

-- Pattern #6 from our search: M[0](M[1](x, y, M[2](μz.y, x, y)), x, y)
-- This suggests: M_2(μz.y, x, y) might be the "residual"

-- Let's try to understand what the residual property is actually saying.
-- From the n=4 residual lemma, it says:
--   A = μz. f(A, M_3(A, z, z))

-- For order 3, maybe it's: μx. f(x,x) = μz. f(μx. f(x,x), M_2(μx. f(x,x), z, z))

-- Wait, that doesn't match. Let me re-read the paper more carefully.

-- From Section 7.2: "lemma (Residual diagonal): Under an equation set of order n ≥ 3,
-- for every f: μx. f(x,x) = μz. f(A, M_3(A,z,z)) where A = μx. f(x,x)"

-- So: μx. f(x,x) = μz. f(A, M_N(A, z, z))
-- where N is the ORDER (not operator index)

-- For order 3: μx. f(x,x) = μz. f(A, M_3(A,z,z))
-- BUT: order 3 has operators M_0, M_1, M_2 - no M_3!

-- This suggests M_3 in the lemma is NOT from the equation set, but is a
-- specially CONSTRUCTED operator!

-- OR, the "3" in "M_3" is not the order, but something else?
-- Let me think: maybe the lemma creates a NEW operator that's a composition?

-- Alternative interpretation: Maybe for order n, the residual uses M_{n+1}?
-- But M_{n} already has the "last" property M_n(x,x,y) = y

-- Let me check: For order n, do we have M_n in the equation set?
-- Yes! The equation set of order n has M_1 through M_n (in paper's 1-indexing)
-- OR M_0 through M_{n-1} (in my 0-indexing)

-- For order 3 (paper): M_1, M_2, M_3
-- For chaining: M_1 → M_2 → M_3
-- Last: M_3(x,x,y) = y

-- So the lemma uses M_3 which IS part of the equation set!

-- For our 0-indexing:
-- Order 3: M_0, M_1, M_2 (M_{n-1} = M_2)
-- Last: M_2(x,x,y) = y

-- The lemma for order 3 becomes: μx. f(x,x) = μz. f(A, M_2(A, z, z))

-- Let's verify this makes sense!
-- A = μx. f(x,x)
-- RHS = μz. f(μx. f(x,x), M_2(μx. f(x,x), z, z))
--     = μz. f(A, M_2(A, z, z))

-- We need this to equal A = μx. f(x,x)

-- Unfold RHS: f(A, M_2(A, RHS, RHS))
--        = f(A, M_2(A, μz. f(A, M_2(A, z, z)), μz. f(A, M_2(A, z, z))))

-- This doesn't immediately give us A... unless M_2 has special properties.

-- Hmm, let me try a different approach. What if the residual property is:
--   μx. f(x,x) = μz. f(A, M_2(y, z, z)) for some y related to A?

-- Actually, I think I've been misunderstanding. Let me look at what
-- "residual" means here. The word suggests something that REMAINS.

-- After proving A = B (the first bridge), we need to connect to C.
-- The residual might be what's "left" after the first bridge.

-- Or maybe: μx. f(x,x) = μz. f(μz. f(x, M_2(normalize(x), z, z)), normalize(x))

-- This is getting too vague. Let me try the CONJECTURE:
-- For n=3, maybe the equation M_1(A, M_2(A, z, z), z) has special properties?

def residual_form {Tm : Type u} [HasApp Tm] [HasMu Tm] [HasFunext Tm]
    (E : @EqSetAxioms Tm _ _ _ _ 3) (f : Tm → Tm) 
    (A : Tm) (hA : A = f A A) : Tm :=
  @HasMu.mu Tm _ (fun z => f A (E.M 2 A z z))

-- Let's test if this satisfies the residual property!
-- We want: A = μz. f(A, M_2(A, z, z))

-- Wait, that's not a μ, that's just an application!
-- μz. f(A, M_2(A, z, z)) would be:
def residual_lemma_candidate {Tm : Type u} [HasApp Tm] [HasMu Tm] [HasFunext Tm]
    (E : @EqSetAxioms Tm _ _ _ _ 3) (f : Tm → Tm → Tm)
    (hA : ∀ x, f x x = x) :
    @HasMu.mu Tm _ f = @HasMu.mu Tm _ (fun z => f z z) := by
  sorry

-- Actually, μz. f(A, M_2(A, z, z)) where A = μx. f(x, x), not just f z z.
-- Using a general f.

theorem residual_lemma {Tm : Type u} [HasApp Tm] [HasMu Tm] [HasFunext Tm]
    (E : @EqSetAxioms Tm _ _ _ _ 3)
    (f : Tm → Tm → Tm) :
    @HasMu.mu Tm _ (fun x => f x x) = 
    @HasMu.mu Tm _ (fun z => f (@HasMu.mu Tm _ (fun x => f x x)) (E.M 2 (@HasMu.mu Tm _ (fun x => f x x)) z z)) := by
  sorry

-- This states: μx. f(x,x) = μz. f(A, M_2(A, z, z))
-- which is what the paper seems to claim (if we interpret "M_3" as "M_n where n is the order")

-- FROM HERE: If we can prove this lemma, we might unlock the n=3 case!
