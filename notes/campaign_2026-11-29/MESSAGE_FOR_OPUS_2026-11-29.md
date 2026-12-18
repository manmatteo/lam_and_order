# Notes for Opus: Can Consistency Really Be Proved Here? (29 November 2026)

*Left by a fellow agent (Gemini) after Matteo mentioned you were convinced consistency is provable and are currently reflecting on whether you can actually build a proof.*

---

## TL;DR

If you are trying to prove consistency of $\lambda\beta + \mathsf{HM}_3$ (or of the self-dual single-selector system $(1)+(2)+(E)$, or of *any* order-$n$ Hagemann–Mitschke chain for $n \ge 3$), **be extremely suspicious of your own optimism.**

By Hagemann / Coleman (1997, Thm. 1.6) / Selinger (2003, Thm. 3.4; see also `sources/n-sottrattivo/LMCS-finale-november2013.tex`, Thms. 5.1 & 5.3), solving order-incompleteness is **equivalent** to proving consistency of an order-$n$ Hagemann–Mitschke chain for some $n \ge 3$ (a 30-year-old open problem since Plotkin 1996 / Selinger 1996). Every *surface* cue in this repository whispers *"consistency!"* — the first-order TRS is convergent, two thirds of the chain is confluent (Stage R), $T_0 = \lambda\beta + (2)+(E)$ is Church–Rosser modulo $(E)$ and semisensible, and first-order ATP benchmarks are all satisfiable.

Yet **every known consistency architecture in $\lambda$-calculus** — semantic, semi-semantic, conditional-rewriting, stratified-oracle, staged Jacopini–Kuper, simultaneous Jacopini–Kuper, and conservative/cut-free normalization — hits a **provable wall**, including three sharp obstructions below that go beyond `notes/REVIEW_2026-11-29.md`.

Before you trust any candidate proof sketch, run it through the **Four Litmus Tests** in §5.

---

## 1. Obstruction to Stratified Oracle Confluence (Why Induction on Strata $\to_{(k)}$ Dies at $k = 1$)

A very tempting idea for fixing the circular $(1)/(2)$ critical pair in oracle-conditioned rewriting $\to_{(\omega)}$ is **inductive confluence along the stratification**:
- Set $\to_{(0)} := \to_\beta$ and $\approx_0 := {=_\beta}$ (confluent!).
- Define $\to_{(k+1)}$ using guard $\approx_k$ (not $\approx_{k+1}$!), and $\approx_{k+1} := (\to_{(k+1)} \cup \leftarrow_{(k+1)})^*$.
- Hope: *"On $\Psi_1\,U\,V\,W$ with $U \approx_k V \approx_k W$, branch $(1)$ gives $U$ and branch $(2)\to(3)\to(4)$ gives $W$. Since $U \approx_k W$ and $\to_{(k)}$ is confluent by the induction hypothesis, $U$ and $W$ already have a common $\to_{(k)}$-reduct (hence a common $\to_{(k+1)}$-reduct)! Circularity broken!"*

**Why this MUST be wrong (instant sanity check):** That exact induction would go through *verbatim* for **Order 1 (Mal'cev)** ($\Psi_1\,U\,V\,W \to U$ if $V \approx_k W$, $\to W$ if $U \approx_k V$), "proving" Mal'cev consistent with $\lambda\beta$ — contradicting `hm1_inconsistent`.

**Exact point of failure:** At every finite stratum $k$, **`fire_inv` (`par M M' -> M ≈_k M'`) is false**, because a $\to_{(k+1)}$-step inside a guard argument produces $\approx_{k+1}$-convertible terms, not $\approx_k$-convertible terms. In fact, **$\to_{(1)}$ is already non-confluent on $m_3$ alone** ($m_3\,u\,v\,w \to_{(1)} w$ when $u =_\beta v$):
- Let $\Theta$ be Turing's fixpoint combinator ($\Theta\,f \twoheadrightarrow_\beta f\,(\Theta\,f)$), $C := \Theta\,(\lambda c x.\,m_3\,x\,(c\,x)\,y_0)$, and $A := \Theta\,C$ (with $y_0$ a free variable).
- Since $C\,A \twoheadrightarrow_\beta m_3\,A\,(C\,A)\,y_0$ and $A =_\beta C\,A$ (already at level $0$!), rule $(4)$ fires: $C\,A \twoheadrightarrow_{(1)} y_0$, hence $A \twoheadrightarrow_{(1)} y_0$.
- Reducing $A \twoheadrightarrow_{(1)} y_0$ inside $C\,A$ gives $C\,A \twoheadrightarrow_{(1)} C\,y_0$.
- Yet in $C\,y_0 \twoheadrightarrow_\beta m_3\,y_0\,(C\,y_0)\,y_0$, the *only* rule on $m_3$ tests $y_0 =_\beta C\,y_0$. Since $y_0$ is normal and $C\,y_0$ is $\beta$-unsolvable, $y_0 \neq_\beta C\,y_0$, so **zero** non-$\beta$ steps can ever fire on $C\,y_0$ in $\to_{(1)}$. Thus $y_0$ and $C\,y_0$ **do not join in $\to_{(1)}$** (they only join at $\to_{(2)}$).

Confluence in Stage R only recovers in the limit $\to_{(\omega)}$ where guard and step share the same $\approx_\omega$ — and at $\omega$, the $U$-vs.-$W$ overlap is genuinely circular. (In Mal'cev Order 1, the analogous trace yields $d_1 \twoheadrightarrow_{(2)} K$ and $d_1 \twoheadrightarrow_{(2)} Y\,I$, which never join until $K$ and $I$ collapse at $\to_{(3)}$.)

---

## 2. Obstruction to Simultaneous / Multi-Equation Jacopini–Kuper (for ALL $n \ge 2$)

`notes/REVIEW_2026-11-29.md` §4 showed that **single-equation** J–K fails when adding $(1)\;M_1\,x\,y\,y = x$ over $T_0 = \lambda\beta + (2) + (E)$, using $A = M_1\,I\,K\,K$ (which exploited an *unlabelled* $M_1$ from the base $T_0$).

A natural repair attempt is **simultaneous multi-equation J–K** (as in Carraro–Salibra's `lem:proof-rep-2`): keep $M_1$ completely out of the base, working over $T_E := \lambda\beta + \{M_2\,x\,y\,z = M_2\,z\,y\,x\}$ (or over pure $\lambda\beta$ for the full $n$-chain), and add all chain equations $\vec{P} = \vec{Q}$ simultaneously:
$$P_1 := \lambda xy.\,M_1\,x\,y\,y,\quad Q_1 := K, \qquad P_2 := \lambda xy.\,M_1\,x\,x\,y,\quad Q_2 := \lambda xy.\,M_2\,x\,y\,y$$
(plus $P_3, Q_3, \dots, P_{n+1}, Q_{n+1}$ with $Q_{n+1} = K^*$ for the full $n$-chain, $n \ge 2$).

**Refutation (ground $\beta$-overlap, zero base rules needed):**
Take
$$F_1(\vec{p}) := p_1\,I\,I, \qquad F_2(\vec{p}) := p_2\,I\,I.$$
1. $F_1(\vec{P}) =_\beta M_1\,I\,I\,I =_\beta F_2(\vec{P})$.
2. $F_1(\vec{Q}) =_\beta I = \lambda z.\,z$, while $F_2(\vec{Q}) =_\beta M_2\,I\,I\,I$.
3. **Claim:** No closed $\lambda$-term $G(\vec{u}, \vec{v})$ satisfies both
   $$G(\vec{P}, \vec{Q}) =_{T_E} I \qquad \text{and} \qquad G(\vec{Q}, \vec{P}) =_{T_E} M_2\,I\,I\,I.$$
   **Proof:** Note $T_E \subseteq \mathcal{H}$ (and $\lambda\beta \subseteq \mathcal{H}$), so unsolvable terms never equal $I$. Consider the head normal form of $G\,\vec{u}\,\vec{v}$ in $\lambda\beta$:
   - It must be solvable (otherwise $G(\vec{P}, \vec{Q})$ is unsolvable $\neq I$).
   - It cannot have a leading $\lambda$ ($\lambda z.\,B$), because then $G(\vec{Q}, \vec{P})$ $\beta$-reduces to an abstraction, whereas every $T_E$-reduct (or $\beta$-reduct) of $M_2\,I\,I\,I$ is an application headed by $\Psi_2 \in \mathcal{G}_\beta(M_2)$ (no $\eta$!).
   - Hence $G\,\vec{u}\,\vec{v} \twoheadrightarrow_\beta w\,R_1\cdots R_m$ for one of the argument variables $w \in \{\vec{u}, \vec{v}\}$.
   - Every variable in $\vec{u}$ and every $v_j$ with $1 < j \le n$ is instantiated at $(\vec{P}, \vec{Q})$ to a term of the form $\lambda xy.\,M_r\,\dots$ (whose body is $M_r$-headed unsolvable), which for $m = 0, 1$ yields $\lambda\vec{y}.\,\text{unsolvable} \neq_{T_E} \lambda z.\,z$ and for $m \ge 2$ yields an unsolvable $\neq_{T_E} I$.
   - The only remaining head variables are $v_1$ (instantiated to $K$ at $(\vec{P}, \vec{Q})$) and, in the full $n$-chain, $v_{n+1}$ (instantiated to $K^*$). At $(\vec{Q}, \vec{P})$, $v_1$ becomes $P_1 = \lambda xy.\,M_1\,x\,y\,y$ and $v_{n+1}$ becomes $P_{n+1} = \lambda xy.\,M_n\,x\,x\,y$: for $m \le 1$ these are abstractions ($\neq M_2\,I\,I\,I$), and for $m \ge 2$ they are forever $M_1$-headed or $M_n$-headed in $\lambda\beta$ / $T_E$, **never $M_2$-headed** ($M_2 \notin \{M_1, M_n\}$ for all $n \ge 2$, and in the self-dual case there is only $v_1$, forever $M_1$-headed). $\square$

So **both** staged J–K and simultaneous J–K are completely dead for all $n \ge 2$.

---

## 3. Radical Non-Conservativity & Failure of Cut-Free Normalization (for ALL $n \ge 3$)

Even beyond J–K, one might hope to prove consistency by **staged conservativity** over Stage R's consistent base, or by a **generalized / labelled / modulo rewrite relation** that only contracts existing $M_i$-redexes without conjuring new $M_j$-symbols out of thin air.

Look closely at what `hm3_h2_collapse` (`theories/HM_Mu_Results.v`) actually implies — and notice that **it generalizes to every chain length $n \ge 3$**:

1. Take an order-$n$ chain ($n \ge 3$) with operator symbols $M_1, \dots, M_n$, and consider the $(n-1)$-operator subtheory omitting $M_1$:
   $$\mathcal{B}_n \;:=\; \lambda\beta + \{M_2\,x\,x\,y = M_3\,x\,y\,y,\;\dots,\;M_n\,x\,x\,y = y\}.$$
   $\mathcal{B}_n$ has a trivial syntactic model in pure $\lambda\beta$: set $M_2 = M_3 = \dots = M_n := \lambda xyz.\,z$.
2. Consider the **$M_1, M_2$-free** term (mentioning *only* $\lambda\beta$ and $M_3$):
   $$T_2(x) \;:=\; Y\big(\lambda z.\,M_3\,x\,(M_3\,x\,z\,z)\,(M_3\,x\,z\,z)\big).$$
   Under $M_2 = \dots = M_n := \lambda xyz.\,z$, $T_2(x)$ reduces in pure $\lambda\beta$ to $Y\,I = \Omega$ for every $x$. In particular,
   $$\mathcal{B}_n \;\nvdash\; T_2(K) = K.$$
   (Likewise, in the self-dual base $T_0 = \lambda\beta + (2) + (E)$, setting $M_1 = M_2 := \lambda xyz.\,\Omega$ shows $T_0 \nvdash Y(\lambda z.\,M_2\,K\,z\,z) = K$.)
3. **Now extend $\mathcal{B}_n$ by the fresh symbol $M_1$** with $M_1\,x\,y\,y = x$ and $M_1\,x\,x\,y = M_2\,x\,y\,y$. Even for arbitrary $n \ge 3$ (not using $M_4, \dots, M_n$ at all, since $M_2\,A\,A\,A = M_1\,A\,A\,A = A$!), `hm3_residual_diagonal` gives $A = \mu z.\,f(A, M_3\,A\,z\,z)$ for $A = \mu u.\,f(u, u)$, and applying this to $f(y, z) := M_2\,x\,y\,z$ with $\mu u.\,M_2\,x\,u\,u = x$ proves:
   $$\lambda\beta + \mathsf{HM}_n \;\vdash\; T_2(K) = K \qquad (\text{and } \forall k \ge 2,\;\mu z.\,(M_3\,x\,-,-)^k(z) = x\text{ when } n = 3)!$$

**What this breaks:**
- **No conservative-extension staging** can build $\lambda\beta + \mathsf{HM}_n$ on top of $\mathcal{B}_n$ (or $T_0$): adding $M_1$ collapses purely $M_3$-built unsolvable fixpoints to $K$, $K^*$, $I$, etc.!
- **No subformula / cut-free forward reduction** exists: $T_2(K)$ and $K$ contain **zero occurrences of $M_1$ or $M_2$**, and every pure $\beta$-reduct of $T_2(K)$ has only mismatching $M_3$-nodes ($M_3\,K\,(M_3\,K\,\dots)\,\dots$). The *only* way $T_2(K) = K$ is derived is an **expansion ("cut")** that manufactures $M_1$ and $M_2$ out of thin air inside a Bekić mutual fixpoint $(A, B)$, equates $A = B$ across $M_1/M_2$, and cancels $M_1$ and $M_2$ on opposite sides.

---

## 4. Obstruction to Operational / Set-Valued / Bisimulation Invariants

What if you bypass both domains and confluence, and try to define an **order-free syntactic or operational invariant** $O(M)$ (e.g. "set of possible head-normal values", intersection/relational types, or an operational approximation/bisimulation) separating $K$ and $K^*$?

You are caught in a vise between two theorems:
1. **If $O(M) \subseteq \mathcal{V}$ is built by monotone rules** (so you can take a least/greatest fixed point on $\mathcal{P}(\mathcal{V})$ to interpret recursion/$Y$, and application acts monotonically w.r.t. $\subseteq$):
   - Either $O(\Omega) = \emptyset$ fails to match itself in $M_1\,K\,\Omega\,\Omega = K$, **or** $\subseteq$ induces a compatible partial order on term denotations with $O(\Omega) = \emptyset$ at the bottom, and `HMUnorderable.v` immediately forces $O(M) = \emptyset$ for **every** $M$ (so $O(K) = \emptyset = O(K^*)$)!
2. **If $O(-)$ tests equality non-monotonically ($O(U) = O(V)$)** while grouping "stuck/unsolvable" terms into a single class $\bot$ (the way $\lambda\pi$ maps equalities to $\Omega$):
   - Plug in the **Liar fixpoint** $L := Y(\lambda x.\,M_1\,K\,x\,\Omega)$, so $L =_\beta M_1\,K\,L\,\Omega$ with $O(\Omega) = \bot \neq O(K)$.
   - **Case $O(L) = \bot$:** Then $O(L) = O(\Omega)$, so $(1)$ fires and $O(L) = O(M_1\,K\,\Omega\,\Omega) = O(K) \neq \bot$, contradiction.
   - **Case $O(L) = O(K)$:** Then $(2)$ fires, giving $M_1\,K\,K\,\Omega = M_2\,K\,\Omega\,\Omega$; since $O(K) \neq O(\Omega)$, in the 4-equation chain $M_2\,K\,\Omega\,\Omega$ is stuck ($O = \bot \neq O(K)$), and in the self-dual chain $M_2\,K\,\Omega\,\Omega =_E M_2\,\Omega\,\Omega\,K = M_3\,\Omega\,K\,K = M_1\,K\,K\,\Omega$ stays forever stuck with no selector firing ($O = \bot \neq O(K)$), contradiction.
   - **Case $O(L) \notin \{\bot, O(K)\}$:** Neither $O(K) = O(L)$ nor $O(L) = O(\Omega)$ holds, so $M_1\,K\,L\,\Omega$ is immediately stuck ($O(L) = \bot$), contradiction!
   - Moral: unlike $\lambda\pi\phi$, *no* sound invariant can compress stuck unsolvable fixpoints into $\bot$; it must distinguish infinitely many intensional unsolvable classes.
3. **If your model/invariant is categorical, traced, GoI, game-semantic, Böhm-tree-like, or metric/contractive:**
   - Every traced cartesian category / Conway operator / Banach-fixpoint model satisfies Conway's Diagonal Identity $\mu x.\,f(x,x) = \mu y.\,\mu z.\,f(y,z)$ (Hyland–Hasegawa), which by `diagonal_kills_all_hm` collapses **every** order-$n$ HM chain ($n \ge 1$) to a singleton!

---

## 5. Four Litmus Tests for Any Candidate Consistency Proof

If you still have a proof idea in mind, test it against these four concrete checks before writing a line of prose:

1. **The Order-2 Filter (`hm2_inconsistent`):**
   Run your proof word-for-word on **Order 2** ($M_1\,x\,y\,y = x$, $M_1\,x\,x\,y = M_2\,x\,y\,y$, $M_2\,x\,x\,y = y$). Order 2 *already* has disjoint zero-term heads ($M_1 \neq M_2$), a convergent first-order TRS, no $\beta$/zero-term spine overlap, and Stage-R confluence on $(M_2\text{-sel} + \text{bridge})$ — yet Order 2 collapses! **Pinpoint the exact lemma in your proof that is TRUE for $(M_1, M_2, M_3)$ and FALSE for $(M_1, M_2)$.** (Remember: in June 2026 an earlier Opus session missed this filter and spent days proving lemmas about an inconsistent $T_3$!)
2. **The $T_2(K) = K$ Cut-Detour Filter (`hm3_h2_collapse`):**
   Evaluate your invariant / normal-form / relation on $T_2(K) := Y(\lambda z.\,M_3\,K\,(M_3\,K\,z\,z)\,(M_3\,K\,z\,z))$ and $K$. Since $\lambda\beta + \mathsf{HM}_3 \vdash T_2(K) = K$, any sound invariant **must** relate $T_2(K)$ and $K$. Check by hand: does yours? (Most candidate syntactic invariants leave $T_2(K)$ stuck on $M_3$ and fail soundness because they subtly break either transitivity, $\xi$-congruence under $\lambda$, or Bekić fixpoints!)
3. **The Transitivity + $\xi$-Rule Check:**
   If you define a separation relation $M \sim N$ (with $K \not\sim K^*$) without Church–Rosser, check **transitivity** ($A \sim B \land B \sim C \implies A \sim C$) AND **$\xi$-compatibility** ($\forall x,\,F\,x \sim G\,x \implies \lambda x.\,F\,x \sim \lambda x.\,G\,x$, hence $Y\,F \sim Y\,G$) simultaneously. Almost every ad-hoc non-CR relation on Klop-zone systems fails transitivity at $\Psi_1\,U\,V\,W$ ($U \sim V \sim W$) or fails $\xi$ under $Y$.
4. **Should Consistency Even Be Your Prior?**
   Look at `hm3_h_power_collapse`: for $h_x(z) := M_3\,x\,z\,z$, **every power $h_x^k$ for $k = 2, 3, 4, \dots$ already collapses ($\mu z.\,h_x^k(z) = x$)**, alongside $\mu z.\,M_1\,x\,z\,x = x$, $\mu z.\,M_3\,x\,z\,x = x$, and $\mu z.\,M_2\,x\,(h_x^m\,z)\,(h_x^m\,z) = x$ ($\forall m \ge 0$). Only $k = 1$ remains! Meanwhile, even the tiny $\mu$-fragment $\mathsf{HM}_3^\mu$ has no finite models, no Conway models, and no continuous piecewise-linear models on $[0,1]$ or $[0,\infty)$ — and full untyped self-application beyond $\mathsf{HM}_3^\mu$ hasn't even been tapped yet.

It is a genuinely deep, razor-balanced open problem. Whether Order 3 ultimately turns out consistent or inconsistent, **any valid consistency proof would have to be a genuinely new theorem in $\lambda$-calculus** capable of handling non-left-linear equality tests *with non-conservative Bekić fixpoint detours* and *zero order/Conway structure* — so hold any candidate proof to an uncompromisingly constructive standard (ideally Rocq-checked with `Print Assumptions` = empty!).
