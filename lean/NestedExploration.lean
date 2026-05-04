-- Exploring nested M_i applications to break the circularity

-- From the paper's attempts, we saw that for n=3:
-- After proving A = B (connecting M_0 to M_1)
-- We're left trying to show: B = C
-- where B uses M_1 and C uses M_2

-- The issue: When we substitute A=B, all structure collapses
-- B = f(M_1(B,B,B), M_1(B,B,B)) = f(B,B)
-- C = g(M_2(B,B,C), M_2(B,B,C))

-- The paper defines:
-- F(a,b) = μx. f(M_0(x,a,b), M_0(x,a,b))
-- G(a,b) = μy.μz. f(M_1(a,b,y), M_1(a,b,z))
-- H(a,b,c) = μy.μz. f(M_2(a,b,y), M_2(a,b,z))

-- With A=B, we get:
-- H(A,A,A) = μy.μz. f(M_2(A,A,y), M_2(A,A,z))
--           = μy.μz. f(y, z)  (by last: M_2(A,A,y) = y)
--           = diagonal!

-- But wait, this is exactly B = μx. f(x,x)!
-- So if we can show H(A,A,A) = A, we're done!

-- The missing piece: Can we use a NESTED application like M_1(M_2(...), M_2(...), ...)?

-- Consider: What if the operators M_i can be applied to RESULTS of other M_j?
-- For instance, can we use M_1 with arguments that involve M_2?

-- From step equations:
-- M_0(x,x,y) = M_1(x,y,y)
-- M_1(x,x,y) = M_2(x,y,y)

-- What if we apply M_1 to (M_2 ...) ?
-- M_1(a, M_2(b,c,d), e) = ??? Not directly given by the equations

-- But we can use functional extensionality!
-- If we can show M_1(a, f, e) = M_1(a, g, e) whenever f = g (extensionality)

-- This suggests: Maybe we need to construct operators that are functions of
-- the FIXPOINTS themselves, not just the raw operators.

-- Let me think about what the RESIDUAL property from the paper says:
-- For n≥3: A = μz. f(A, M_2(A, z, z))
--           where A = μx. f(x, x)

-- This is interesting! It says that instead of M_1(A,A,z) = z,
-- we might get M_1(A, A, M_2(A,z,z)) = something useful!

-- The proof of the residual property for n=4 was "identical" to n=3,
-- suggesting it's a general pattern.

-- Let's explore: For n=3, we have M_0, M_1, M_2
-- The residual says: A = μz. f(A, ??)

-- From the step: M_0(x,x,y) = M_1(x,y,y) and M_1(x,x,y) = M_2(x,y,y)
-- So M_0(x,x, M_1(x,y,y)) = M_1(x, M_1(x,y,y), M_1(x,y,y))

-- Using M_1(x,x,z) = M_2(x,z,z):
-- M_0(x, x, M_1(x,y,y)) = M_1(x, M_1(x,y,y), M_1(x,y,y))
-- Comparing with residual form...

-- Actually, let's look at the RESIDUAL DIAGONAL lemma from the paper:

-- For n≥3: μx. f(x,x) = μz. f(A, M_3(A, z, z)) where A = μx. f(x,x)

-- Wait, that doesn't look right. Let me re-read...
-- From the paper Section 7.2:
-- "lemma (Residual diagonal): Under an equation set of order n ≥ 3, for every f:
-- μx. f(x,x) = μz. f(A, M_3(A,z,z)) where A = μx. f(x,x)"

-- Hmm, this seems circular or ill-typed. Let me check if this makes sense...
-- Actually re-reading: maybe it's μz. f(A, M_3(A,A,z)) ?
-- Or perhaps the indices are off?

-- Let me check the n=4 case which says it's "identical":
-- "lemma (Residual diagonal): A = μz. f(A, M_3(A,z,z))"

-- This is getting confusing with the indexing. Let me try a different approach.

-- What if we try to construct a "telescoping" fixpoint?
-- For n=2, we had:
-- A = μx. f(M_1(x,A,A), M_1(x,A,A))  (from F(A,A))
--   = μx. f(x, x)  (since M_1(x,A,A) = M_1(x,A,A)... not helpful)
--   Actually: M_1(x,A,A) = x by head!
--   So: A = μx. f(x, x) ✓

-- For n=3, following the same pattern:
-- A = μx. f(M_0(x,A,A), M_0(x,A,A)) = μx. f(x, x)  (by head)
--   (using mutual fixpoint for F(a,b)=μx. f(M_0(x,a,b), M_0(x,a,b)) and G(a,b)=...)

-- B = μy.μz. f(M_1(A,B,y), M_1(A,B,z))
--   With A=B: B = μy.μz. f(M_1(A,A,y), M_1(A,A,z))
--   M_1(A,A,y) = ? We have M_1(A,A,y) but no equation for this directly
--   We only know M_0(A,A,y) = M_1(A,y,y) and M_1(A,A,y) = M_2(A,y,y)...

-- Aha! Maybe we need to use the fact that when A=B:
-- M_1(A,A,y) needs to equal something!

-- Wait, by step with i=0: M_0(A,A,y) = M_1(A,y,y)
-- We know M_0(A,A,y) = y (by head, since M_0(x,y,y) = x, so M_0(A,A,y) = A? No!)
-- M_0(x,y,y) = x, so M_0(A,A,y) = A, not y

-- And M_1(A,y,y) = ??? not given by any equation

-- I think I'm getting confused. Let me re-examine what we know for certain.

-- For n=3 equation set M_0, M_1, M_2 (0,1,2 in Lean):
-- head: M_0(x,y,y) = x
-- step 0 < 2: M_0(x,x,y) = M_1(x,y,y)
-- step 1 < 2: M_1(x,x,y) = M_2(x,y,y)
-- last (n-1=2): M_2(x,x,y) = y

-- Now in the 3-way mutual fixpoint:
-- F(a,b,c) = μx. f(M_0(x,a,b), M_0(x,a,b))
--           = μx. f(M_0(x,a,b), M_0(x,a,b))  (trivially)
-- G(a,b,c) = μy.μz. f(M_1(a,b,y), M_1(a,b,z))
-- H(a,b,c) = μy.μz. f(M_2(a,b,y), M_2(a,b,z))

-- With A=F(A,B,C), B=G(A,B,C), C=H(A,B,C)...
-- Actually, the 3-way mutual fixpoint would be:
-- ∃ A B C, A = F(A,B,C) ∧ B = G(A,B,C) ∧ C = H(A,B,C)

-- From the paper's description, applying it to n=3:
-- Unfold A once: A = f(M_0(A,A,B), M_0(A,A,B))
--                         = f(M_1(A,B,B), M_1(A,B,B))  (by step if A = A and we need B=B...)
-- Hmm, M_0(A,A,B) by step at i=0: M_0(A,A,B) = M_1(A,B,B) ✓
-- So: A = f(M_1(A,B,B), M_1(A,B,B))

-- Similarly, unfold B twice: B = f(M_1(A,B,B), M_1(A,B,B))
--   (by unfolding μy.μz. once for each μ)
-- Wait, that gives B = f(M_1(A,B,B), M_1(A,B,B))
-- And A = f(M_1(A,B,B), M_1(A,B,B))
-- So A = B ✓ (the first bridge)

-- Now with A=B, unfold H: C = μy.μz. f(M_2(A,A,y), M_2(A,A,z))
--                              = μy.μz. f(y, z)  (by last: M_2(A,A,y) = y)
--                              = same as A = μx. f(x,x)!

-- So C = μy.μz. f(y,z) which is what we want!
-- After proving A=B, we get B = f(M_1(A,A,B), M_1(A,A,B))
--                           = f(M_2(A,B,B), M_2(A,B,B))  (by step with i=1, if A=B)

-- Wait, let me redo this more carefully with the equations:

-- GIVEN:
-- 1. M_0(x,y,y) = x (head)
-- 2. M_0(x,x,y) = M_1(x,y,y) (step, i=0)
-- 3. M_1(x,x,y) = M_2(x,y,y) (step, i=1, since 1 < 2
-- 4. M_2(x,x,y) = y (last)

-- Define: A = μx. f(M_0(x,A,B), M_0(x,A,B))
--          B = μy.μz. f(M_1(A,B,y), M_1(A,B,z))
--          C = μy.μz. f(M_2(A,B,y), M_2(A,B,z))
-- With: A = F(A,B,C)? Or A = F(A,B)? The paper uses 2-way MFPs.

-- Actually, for n=3, maybe we need a 3-way mutual fixpoint!
-- But the paper says "steps 1-7 out of 8 were verified",
-- suggesting they got close but couldn't finish.

-- Let me think differently. The residual lemma says:
-- For n≥3: μx. f(x,x) = μz. f(A, M_3(A,z,z)) where M_3 is... but n=3 only goes up to M_2!

-- I think there's confusion about indexing. Let me re-read the lemma from the Lean codebase.

-- From the paper: "lemma (Residual diagonal): Under an equation set of order n ≥ 3, for every f: μx. f(x,x) = μz. f(A, M_3(A,z,z))

-- Wait, for order n=3 we have M_0, M_1, M_2.
-- So M_3 doesn't exist. Unless... 

-- Oh! I think the lemma uses M_n where n is the ORDER, not the operator index.
-- So for order 3: μx. f(x,x) = μz. f(M_3(A,z,z)) and M_3 is a special continuation operator.

-- But the equation set doesn't have M_3. So this must be a separately constructed operator!

-- Or maybe the lemma is misstated? Let me check if there's a Lean theorem for this.

-- The key insight: We might need to construct NEW operators that are combinations of M_i,
-- not just the raw M_i from the equation set!

-- For instance, what if we define:
-- J(A,y) = μz. f(A, M_2(A,y,z), M_2(A,y,z))  or something?

-- Or alternatively: K(x) = μy.μz. f(M_2(x,y), M_2(x,z))  (dropping the middle argument)

-- Actually, looking at the residual lemma in `Inconsistency_N3_Nested.v`:
-- "A = μz. f(A,           
--          mi_3 A z z)     {right : ... }"

-- So it uses mi_3, which is M_2 in 0-indexing!

-- "A = μz. f(A, M_2(A, z, z))"

-- So: μx. f(x,x) = μz. f(μx. f(x,x), M_2(μx. f(x,x), z, z))

-- Let's try to prove this! Let Y = μz. f(μx. f(x,x), M_2(μx. f(x,x), z, z))

-- Unfold Y once: Y = f(μx. f(x,x), M_2(μx. f(x,x), Y, Y))
--                               = f(A, M_2(A, Y, Y))

-- We want Y = A = μx. f(x,x)
-- So we need: μx. f(x,x) = f(μx. f(x,x), M_2(μx. f(x,x), μx. f(x,x), μx. f(x,x)))
--                        = f(A, M_2(A, A, A))
--                        = f(A, A)  (by ???) not necessarily!

-- Hmm, this only works if M_2(A, A, A) = A, which isn't given.

-- Let me re-read the lemma more carefully from the paper...

-- Okay I think I need to look at what was actually attempted in the nested fixpoint approach.
-- The advantage of a 3-way fixpoint (or N-way for order n) is that we have more degrees of freedom.

-- Let me try a different direction: What if we use a 4-way mutual fixpoint for n=3?
-- With F, G, H, and one more operator that uses the residual structure?

-- Or, simplest: What if n=3 is provable with just the right instantiation of the general n-way mutual fixpoint?

-- The key question: Can we find F, G, H for the 3-way fixpoint such that all 3 equations give us ­the diagonal?

def F (A B : Tm) (M : Nat → Tm → Tm → Tm → Tm) : Tm := sorry

def G (A B C : Tm) (M : Nat → Tm → Tm → Tm → Tm) : Tm := sorry

def H (A B C : Tm) (M : Nat → Tm → Tm → Tm → Tm) : Tm := sorry

-- We need: F(a,b,c) = some function that leads to the diagonal
theorem n3_attempt : ∃ A B C,
  A = F A B C ∧ B = G A B C ∧ C = H A B C := by sorry
