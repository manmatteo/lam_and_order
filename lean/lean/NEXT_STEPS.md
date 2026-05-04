# Next Steps for Proving n ≥ 3 Inconsistency

## Summary of Current Work

We now have:
1. ✅ **Formal Framework**: Type classes for the calculus (HasApp, HasMu, HasFunext, HasMutualFixpoint) in `Calculus.lean`
2. ✅ **Equation Sets**: Structures for order-n equation sets with head/step/last axioms
3. ✅ **Obstruction Formalized**: Bridge operator circularity for n≥3
4. ✅ **Automated Search**: Found 15 patterns with nested M_i applications
5. ✅ **μ-Morphism**: Added axiom that if f = g then μf = μg

## What We've Discovered

### Pattern #6 (Most Interesting)
```
M[0](M[1](x, y, M[2](μz.y, x, y)), x, y)
```
This shows: M_2(μz.y, ...) where μz.y appears nested inside M_0.

**Key insight**: Maybe μz.y is the residual when y is a free variable?

### What's Still Missing

The paper claims a **"residual diagonal lemma"** but doesn't fully prove it:
```
μx. f(x,x) = μz. f(A, M_n(A, z, z))  where A = μx. f(x,x)
```

For n=3: `μx. f(x,x) = μz. f(A, M_2(A, z, z))`

**This lemma is not obviously true from the axioms alone!**
We'd need to construct a new operator or prove this compositionally.

## Concrete Next Steps

### Step 1: Verify μ-morphism is sufficient

Can we prove the diagonal lemma for n=2 **using only** μ-morphism?

```lean
theorem diagonal_lemma_n2 {Tm} [HasApp] [HasMu] [HasFunext] (E : EqSetAxioms 2) (f : Tm → Tm → Tm) :
    @HasMu.mu Tm _ (fun x => f x x) = 
    @HasMu.mu Tm _ (fun y => @HasMu.mu Tm _ (fun z => f y z)) := by
  -- Use mutual fixpoint to get A, B
  obtain ⟨A, B, hA, hB⟩ := HasMutualFixpoint.mutual_fixpoint
  -- F = fun a b => μx. f(M_0 x a b)(M_0 x a b)
  -- G = fun a b => μy.μz. f(M_1 a b y)(M_1 a b z)
  -- Prove A = B
  -- Prove A = μx. f(x,x)
  -- Prove B = μy.μz. f(y,z)
  sorry
```

If we can prove this using μ-morphism, it might scale to n=3…

### Step 2: Try proving the residual lemma for n=3

Let's (re)state it clearly:

```lean
theorem residual_lemma_n3 {Tm} [HasApp] [HasMu] [HasFunext] (E : EqSetAxioms 3) (f : Tm → Tm → Tm) :
    @HasMu.mu Tm _ (fun x => f x x) = 
    @HasMu.mu Tm _ (fun z => f A (E.M 2 A z z)) := by
  -- where A = μx. f(x,x)
  sorry
```

### Step 3: Use automated patterns

Pattern #6 was: `M[0](M[1](x, y, M[2](μz.y, x, y)), x, y)`

Let's instantiate this with actual μ terms:
- Define `residual := @HasMu.mu Tm _ (fun z => E.M 2 (sorry) z z)`
- Construct an operator using nested M_i
- Test if it satisfies bridge properties

### Step 4: External solver (Z3/Vampire)

We can use Z3 to:
- Check if the axioms are satisfiable for n≥3
- Find counterexamples if they exist
- Explore term combinations systematically

**Installation needed**: We'd need the `z3` Python bindings or a way to call Z3 from Lean.

### Step 5: Build the actual proof

The insight from the paper (and your colleague) is:
- Use **nested M_i applications** to build operators that can't collapse
- Use **multiple levels of fixpoint nesting** (3-way, 4-way)...
- Or just: nest single M_i calls more deeply

For n=3, strategy:
1. Define a pattern for each mutual fixpoint that's MORE COMPLEX
2. Show it doesn't collapse
3. Connect to μz. z

---

## Immediate Action Items

**This week:**
1. Complete the μ-morphism based proof of n=2 diagonal lemma
2. State the residual lemma for n=3 explicitly
3. Formalize pattern #6 as a concrete Lean expression
4. Decide: do we need Z3 for automated exploration?

**Later:**
- Try proving n=3 using the residual + μ-morphism
- Or try constructing an operator that witnesses the 3-way mutual fixpoint

---

*Based on automated pattern search, Pattern #6 is our best bet!*
