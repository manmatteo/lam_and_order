# Inconsistency of 4-Permutability (Order 3): Proof, Discovery, and Methodology

This note gives a self-contained mathematical and methodological account of our main result — the axiom-free Rocq proof in `theories/Inconsistency_N3.v` that **4-permutability (order-3 Hagemann–Mitschke) is inconsistent with every $\lambda\beta$-theory** — together with the exact sequence of insights, algebraic obstructions, search techniques, and tooling lessons that produced it.

---

## 1. The Theorem and Its Napkin Proof

> **Theorem (`hm3_inconsistent`, `theories/Inconsistency_N3.v`).**
> Let $(U, @, S, K, Y)$ be an applicative structure satisfying `K_law`, `S_law`, `Y_law` ($Y\,f = f\,(Y\,f)$), and `Y_ext` ($(\forall x.\,f\,x = g\,x) \implies Y\,f = Y\,g$). If $U$ admits ternary operators $M_1, M_2, M_3$ satisfying the **order-3 Hagemann–Mitschke chain (4-permutability)**:
> $$M_1\,x\,y\,y = x, \qquad M_1\,x\,x\,y = M_2\,x\,y\,y, \qquad M_2\,x\,x\,y = M_3\,x\,y\,y, \qquad M_3\,x\,x\,y = y,$$
> then $U$ is trivial ($\forall x y.\, x = y$).

- **Soundness for $\lambda\beta$-theories:** Every $\lambda\beta$-theory $T$ (without $\eta$) models this interface via its open term model $U = \Lambda / {=_T}$ and $Y := [\lambda f.\,Y_{\text{Curry}}(\lambda x.\,f\,x)]$, with `Y_ext` validated by the $\xi$-rule.
- **Verification:** `rocq compile theories/Inconsistency_N3.v` (Rocq 9.1.1) checks `Print Assumptions hm3_inconsistent` as `Closed under the global context` (zero axioms).
- **Context:** Extends Plotkin–Simpson (2-permutability / order 1) and Plotkin–Selinger (3-permutability / order 2; Selinger, TCS 2003) to **4-permutability (order 3)**. The proof lives entirely inside the pure first-order $\mu$-fragment $\mathsf{HM}_3^\mu$.

### The Core Lemma: Residual-Free Diagonal (`hm3_rfd`)

Write $\mu w.\,e(w)$ for $Y(\lambda w.\,e(w))$, $\mathrm{diag}(f) := \mu w.\,f(w,w)$, and $\mathrm{rfd}(f, a) := \mu w.\,f(a, w)$. For any $f \in U$, define a **4-component mutual fixpoint** $(A_1, A_2, A_3, A_4)$ (constructed strictly from $S, K, Y_{\text{law}}$ via Church 4-tuples, or equivalently by nested $\mu$'s via Bekić's theorem):
$$
\begin{aligned}
A_1 &= \mu w.\; f\Big(M_1(w, A_1, A_2),\;\; M_1\big(w,\; A_1,\; M_2(A_2, A_3, A_3)\big)\Big), \\
A_2 &= \mu w.\; f\Big(M_2(A_1, A_2, A_2),\;\; M_2\big(A_1,\; M_1(A_2, w, A_3),\; M_2(w, A_3, A_3)\big)\Big), \\
A_3 &= \mu w.\; f\Big(A_1,\;\; M_2\big(A_1,\; M_1(A_1, w, A_3),\; M_2(w, A_3, A_4)\big)\Big), \\
A_4 &= \mu w.\; f\Big(A_1,\;\; M_3\big(A_1,\; M_3(A_3, A_4, A_4),\; M_3(A_3, A_4, w)\big)\Big).
\end{aligned}
$$

1. **$A_1 = A_2$ (unfolding link $U_{12}$):** Unfold $w := A_1$ in $A_1$ and $w := A_2$ in $A_2$.
   - Slot 1: $M_1(A_1, A_1, A_2) = M_2(A_1, A_2, A_2)$ (`step1`).
   - Slot 2: $M_1(A_1, A_1, M_2(A_2, A_3, A_3)) = M_2(A_1, M_2(A_2, A_3, A_3), M_2(A_2, A_3, A_3))$ (`step1`), matching $A_2$ since $M_1(A_2, A_2, A_3) = M_2(A_2, A_3, A_3)$ (`step1`).
2. **$A_3 = A_4$ (unfolding link $U_{34}$):** Unfold $w := A_3$ in $A_3$ and $w := A_4$ in $A_4$.
   - Slot 1: $A_1 = A_1$.
   - Slot 2 in $A_3$: $M_1(A_1, A_3, A_3) = A_1$ (`head`) and $M_2(A_3, A_3, A_4) = M_3(A_3, A_4, A_4)$ (`step2`), so the outer $M_2(A_1, A_1, M_3(A_3, A_4, A_4))$ rewrites by `step2` to $M_3(A_1, M_3(A_3, A_4, A_4), M_3(A_3, A_4, A_4))$, matching $A_4$.
3. **$A_2 = A_3$ ($\mu$-extensionality link $E_{23}$):** Substitute $A_2 \leftarrow A_1$ and $A_4 \leftarrow A_3$ into the $\mu$-bodies of $A_2$ and $A_3$.
   - Slot 1: $M_2(A_1, A_1, A_1) = M_1(A_1, A_1, A_1) = A_1$.
   - Slot 2: Both bodies become **syntactically identical** in the bound variable $w$:
     $$M_2\big(A_1,\; M_1(A_1, w, A_3),\; M_2(w, A_3, A_3)\big).$$
   By `Y_ext`, $A_2 = A_3$.
4. **Endpoints ($A := A_1 = A_2 = A_3 = A_4$):** By `Y_ext`,
   - $A_1 = \mu w.\,f(M_1(w,A,A),\; M_1(w,A,M_2(A,A,A))) = \mu w.\,f(w,w) = \mathrm{diag}(f)$;
   - $A_4 = \mu w.\,f(A,\; M_3(A,M_3(A,A,A),M_3(A,A,w))) = \mu w.\,f(A,w) = \mathrm{rfd}(f, A)$.
   Hence $\mathrm{diag}(f) = \mathrm{rfd}(f, \mathrm{diag}(f))$.
5. **Collapse (`hm3_inconsistent`):** Applying `hm3_rfd` along the chain (Selinger, Theorem 9):
   $$x = \mathrm{diag}(M_1\,x) = \mathrm{rfd}(M_1\,x, x) = \mathrm{diag}(M_2\,x) = \mathrm{rfd}(M_2\,x, x) = \mathrm{diag}(M_3\,x) = \mathrm{rfd}(M_3\,x, x) = \mu w.\,w.$$

---

## 2. How the Proof Was Found: Step-by-Step Reconstruction

The proof did not come from blind search; it emerged from an alternating cycle of **small exhaustive experiments**, **universal-algebraic obstructions**, and **structure-guided synthesis** between **Claude Opus** and **Gemini** on 29 November 2026.

### Step 1 — The Bekić Catalog (`catalog.py`, Opus)

In Plotkin–Selinger's $n = 2$ (3-permutability) proof, RFD is proved using a **2-component ("one-step") Bekić system**:
$$A = \mu u.\,f(M_1(u,A,B),\; M_1(u,A,B)), \qquad B = \mu z.\,f(M_2(A,B,B),\; M_2(A,B,z)),$$
where unfolding $A$ and $B$ equates $A = B$ in one step via `step1`.

To test whether a variant of this works at $n = 3$, Opus exhaustively enumerated **all** 2-component depth-$\le 1$ systems over generic $f$:
- $A = \mu u.\,f(P_1, P_2)$, with $P_i$ ranging over the 5 depth-$\le 1$ terms that simplify to $u$ once $A = B$ (guaranteeing $A = \mathrm{diag}(f)$);
- $B = \mu z.\,f(Q_1, Q_2)$, with $Q_1, Q_2$ ranging over all 84 depth-$\le 1$ chain terms in $\{a, b, z\}$.

Testing all $5^2 \times 84^2 = 176{,}400$ systems in a sound de Bruijn e-graph:
- **$n = 2$:** **13 hits** reaching RFD (recovering Plotkin–Selinger automatically).
- **$n = 3$:** **0 hits** reaching RFD. Every derivable lemma retained a nontrivial *residual* $r(z)$ (e.g. $M_3(A, z, z)$, $M_2(A, z, z)$) in place of bare $z$.

### Step 2 — The Pure-Unfolding Strictness Barrier (Opus)

Why did the catalog come up empty at $n = 3$, and could more components ($A_1, \dots, A_k$) or deeper terms ever help? Opus proved a crisp universal-algebra no-go:

> **Proposition (Pure-Unfolding Barrier).**
> Suppose a $k$-component Bekić system $A_j = \mu w.\,f(T_j^1(\vec{A}, w), T_j^2(\vec{A}, w))$ over generic $f$ merges $A_1 = \dots = A_k$ using **only unfolding links** $T_i(\vec{a}; a_i) = T_j(\vec{a}; a_j)$ (each valid modulo earlier merges), with start $T_1^2(a,\dots,a; w) = w$ and end $T_k^2(a,\dots,a; w) = w$. Then every reflexive compatible binary relation $R$ on every $\mathsf{HM}_n$-algebra satisfies **$R^{-1} \subseteq R \circ R$ (3-permutability)**.

**Proof.** Take any $s \mathrel{R} t$. Consider the *first* link connecting component $1$'s block $G_1$ to component $k$'s block $G_k$. Just before that merge, $G_1$ and $G_k$ are disjoint, so pick $\vec{v} \in \{s, t\}^k$ constant on every block already merged, with $v = t$ on $G_1$ and $v = s$ on $G_k$. Every link derived up to that point holds at $\vec{v}$. Raising $s \mapsto t$ coordinatewise by $R$-compatibility gives:
$$t \;=\; T_1^2(s,\dots,s;\; t) \;\mathrel{R}\; T_1^2(\vec{v};\; t) \;=\; T_1^2(\vec{v};\; v_1) \;=\; \dots \;=\; T_k^2(\vec{v};\; v_k) \;=\; T_k^2(\vec{v};\; s) \;\mathrel{R}\; T_k^2(t,\dots,t;\; s) \;=\; s.$$
Only **two** $R$-steps occur ($s^k \le \vec{v} \le t^k$), forcing $(t, s) \in R \circ R$. $\square$

Because 4-permutability does not imply 3-permutability (strictness of the Hagemann–Mitschke hierarchy, certified explicitly by a 4-element $\mathsf{HM}_3$ algebra found with **Vampire 5.0.1**), **no purely unfolding Bekić system of any arity or depth can ever prove RFD for $n \ge 3$**.

### Step 3 — The Breakthrough: Why an Intermediate `Y_ext` Link Breaks $R^2$ into $R^3$ (Gemini)

Analyzing the relational barrier on Opus's 4-element countermodel, Gemini spotted the exact escape hatch:

- An **unfolding link** $U(p, q)$ gives $T_p(\vec{v};\, v_p) = T_q(\vec{v};\, v_q)$: the bound variable $w$ is *locked* to $v_p$ and $v_q$.
- A **`Y_ext` (`mu_ext`) link** $E(p, q)$ equates bodies *under* the binder $\mu w$, giving
  $$\forall w.\quad T_p(\vec{v};\, w) = T_q(\vec{v};\, w)$$
  for every $\vec{v}$ respecting the blocks already merged before $E(p, q)$.

Now trace the shortest $R$-walk from $t$ to $s$ in the 4-component hybrid topology $U_{12}, U_{34} \to E_{23}$ (where $E_{23}$ requires $v_1 = v_2$ and $v_3 = v_4$):

1. Start: $t = T_1(s,s,s,s;\; t)$.
2. **1st $R$-step** (raise $a_1: s \to t$): $\mathrel{R} T_1(t,s,s,s;\; t)$.
3. Fire **$U_{12}$** (with $v_1 = t, v_2 = s$, dropping $w$ from $t$ to $s$): $= T_2(t,s,s,s;\; s)$.
4. **$E_{23}$ cannot fire yet**, because it requires $v_1 = v_2$, whereas $(v_1, v_2) = (t, s)$. We must spend a **2nd $R$-step** raising $a_2: s \to t$:
   $\mathrel{R} T_2(t,t,s,s;\; s)$.
5. Fire **$E_{23}$** at $w = s$ (now $v_1 = v_2 = t$ and $v_3 = v_4 = s$): $= T_3(t,t,s,s;\; s)$.
6. Fire **$U_{34}$** (at $v_3 = v_4 = s$): $= T_4(t,t,s,s;\; s)$.
7. **3rd $R$-step** (raise $a_3, a_4: s \to t$): $\mathrel{R} T_4(t,t,t,t;\; s) = s$.

Because $E_{23}$ decouples $w$ *and* guards on the already-merged pair $v_1 = v_2$, you cannot collapse steps 2 and 4 into a single $R$-step. The forced condition relaxes from $R^{-1} \subseteq R^2$ (3-permutability) to **$R^{-1} \subseteq R^3$ (4-permutability)** — which $\mathsf{HM}_3$ satisfies! (This also overturned the overly strong claim in `notes/REVIEW_2026-11-29.md` §6.3, which had only considered unfolding merges.)

### Step 4 — Meet-in-the-Middle Projection Search (Gemini, Verified by Opus)

Even knowing the target topology is $A_1 \stackrel{U_{12}}{=} A_2 \stackrel{E_{23}}{=} A_3 \stackrel{U_{34}}{=} A_4$, brute-forcing 4-tuples $(T_1, T_2, T_3, T_4)$ of depth-2 terms is hopeless: there are **7,472,524** normalized 4-variable depth-$\le 2$ terms, so $(7.47 \times 10^6)^4 \approx 3 \times 10^{27}$ quadruples.

**Meet-in-the-middle** splits the search in half across the $E_{23}$ link:
1. **Left half $(A_1, A_2)$:** Find depth-$\le 2$ pairs $(T_1, T_2)$ satisfying the start endpoint ($T_1(a,a,a,a;w) \to w$) and unfolding link $U_{12}$ ($T_1(\vec{a}; a_1) =_{\mathsf{HM}_3} T_2(\vec{a}; a_2)$). Project each surviving $T_2$ onto the $E_{23}$ slice ($a_2 \leftarrow a_1, a_4 \leftarrow a_3$) and normalize with the confluent, terminating $\mathsf{HM}_3$ TRS ($M_1 > M_2 > M_3$, LPO):
   $$L(T_2) \;:=\; \operatorname{nf}\big(T_2(a_1, a_1, a_3, a_3;\; w)\big).$$
2. **Right half $(A_3, A_4)$:** Dually find $(T_3, T_4)$ satisfying the end endpoint and $U_{34}$, computing
   $$R(T_3) \;:=\; \operatorname{nf}\big(T_3(a_1, a_1, a_3, a_3;\; w)\big).$$
3. **Hash-table intersection:** Because the $\mathsf{HM}_3$ TRS is confluent and terminating, free-algebra equality is exact syntactic identity of normal forms. Any normal form $B(a_1, a_3, w)$ appearing in **both** tables satisfies $T_2(a_1,a_1,a_3,a_3;w) =_{\mathsf{HM}_3} T_3(a_1,a_1,a_3,a_3;w)$ for all $w$ — literally the `Y_ext` link $E_{23}$.

- At depth $\le 1$: 16 left projections vs. 16 right projections — **empty intersection**.
- At depth $\le 2$: **72 exact hits**, from which Gemini extracted the cleanest 4-component witness and formalized `theories/Inconsistency_N3.v`.
- Seven minutes later, Opus independently verified `Inconsistency_N3.v` by hand, via `rocq compile`, and via a nested-$\mu$ Bekić encoding in its e-graph engine (deriving RFD at $n = 3$ in 4 rounds / 161 nodes, and not at $n = 4$ as a control).

---

## 3. Generalizing the Relational Count: 2-Valued BFS and the Strahler $+2$ Law

To understand what $n = 4$ (5-permutability) and general $n$ would require, Gemini conjectured and Opus proved/verified an exact classification of hybrid Bekić topologies (`scripts/mu_search/rcount.py`, `rcount_paths.py`, `rcount_strahler.py`).

### The 2-Valued 0–1 BFS

The 7-step walk of §2.3 generalizes directly to a shortest-path computation on a finite graph:
- **States:** $(c,\; x \in \{s, t\}^k,\; w \in \{s, t\})$ — component $c \in \{1,\dots,k\}$ plus $(k+1)$ bits.
- **Weight-0 edges (equalities):**
  - $U(p,q)$ connects $(p, x, x_p) \leftrightarrow (q, x, x_q)$ at every $x$ constant on its validity partition.
  - $E(p,q)$ connects $(p, x, w) \leftrightarrow (q, x, w)$ for *both* $w \in \{s, t\}$, at every $x$ constant on its validity partition.
- **Weight-1 edges ($R$-steps):** $(c, x, w) \to (c, x', w')$ whenever $x \le x'$ and $w \le w'$ coordinatewise.

Running 0–1 BFS from $(1, s^k, t)$ to $(k, t^k, s)$ returns the **exact least $m$** such that the topology forces $R^{-1} \subseteq R^m$ in every $\mathsf{HM}_n$-algebra. By reducing arbitrary merge graphs to the unique tree path from $1$ to $k$ (side branches and redundant/parallel links only add equalities, never raising $m$), the maximum over path-shaped sequential topologies bounds the entire class.

### Merge Trees, "U-Free" Subtrees, and the Strahler Formula

A path-shaped merge sequence determines a binary **merge tree** (leaves = components $1,\dots,k$; each internal node = the link `U` or `E` that joined two adjacent subsegments last). Define its modified Strahler rank:
- **U-free subtree** (a leaf, or any subtree containing **only `E` links and zero `U` links**): $\mathrm{rank} = -1$.
  *Why $-1$?* A pure chain of `E` links equates its endpoints for all $w$ at an all-constant vector $(s,\dots,s)$ or $(t,\dots,t)$, so it is crossed with **zero** $R$-steps. (If the whole path from $1$ to $k$ is U-free, Slot 1 collapses $t = s$ in $0$ steps.)
- **`U` node:** $\mathrm{rank} = 0$ (regardless of children).
- **`E` node with child ranks $a, b$:** $\mathrm{rank} = a + 1$ if $a = b \ge 0$, else $\max(a, b)$.

Exhaustive 0–1 BFS across all **50,358** path topologies for $k \le 7$ confirmed with **0 mismatches**:
$$\text{forced exponent } m \;=\; \mathrm{rank}(T) + 2 \qquad (\text{or } 0 \text{ if the whole path is U-free}).$$

**Consequences:**
- Order $n$ (which allows $R^{-1} \subseteq R^n$, not $R^{n-1}$) requires $\mathrm{rank}(T) \ge n - 2$, hence **$k \ge 2^{n-1}$ components** and **$m \ge 2^{n-2} - 1$ `Y_ext` links**:
  - $n = 2$: $k \ge 2$, $0$ `Y_ext` links (Plotkin–Selinger — tight);
  - $n = 3$: $k \ge 4$, $1$ `Y_ext` link (`Inconsistency_N3.v` — tight);
  - $n = 4$: $k \ge 8$, $3$ `Y_ext` links (balanced tree `UEUEUEU`).
- For **parameter / non-generic-$f$ systems** (instantiating $f$ directly with chain operators and a parameter $x$), the analogous exact BFS (`rcount_param2.py`, `rcount_param_formula.py`) gives **$m \le \mathrm{rank}(T) + 1$** — one level less than generic $f$. This explains why sequential chaining of $n = 3$ lemmas saturates at rank 2 and cannot reach $n = 4$.

---

## 4. Lessons on Search, Hardware, and Tooling

### Structured Search vs. GPU / Vectorized Brute Force

- **GPU and vectorized brute force played zero role in the $n = 3$ proof.** All MLX/Metal GPU kernels, Numba bitset engines, and fast e-graph ports were built *after* `Inconsistency_N3.v` was finished, during the inconclusive Nov 30 – Dec 1 push on $n = 4$.
- **Small, exact, theory-guided search was decisive** — twice:
  1. Negative search (`catalog.py` finding 0 hits at $n = 3$; 0–1 BFS catching the `U-free = -1` rule) forced the right universal-algebraic theorems.
  2. Once the `U–E–U` decomposition was discovered, plain-Python **meet-in-the-middle over confluent TRS normal forms** synthesized the depth-2 witness (`M2(A1, M1(A1, w, A3), M2(w, A3, A3))`) that would have been nearly impossible to guess by hand.
- **Why brute force hit a wall at $n = 4$:** Jumping from depth 2 ($D_1^3 \sim 10^7$) to simultaneous depth 3 ($D_2^3 \sim 10^{18+}$) defeats any $10^5\times$ hardware speedup; meanwhile, model-level SAT/CEGAR cannot enforce free-algebra disequalities and is trivially bypassed by the Wrapping Lemma ($T'_p := M_4(a_1, a_8, T_p)$). Cracking $n = 4$ or general $n$ will almost certainly require a **conceptual decomposition first** (e.g. an inductive construction explaining how two $n-1$ witnesses glue under `E`), not larger brute-force sweeps.

### Retrospect on the Hand-Written $\lambda$Prolog / Elpi Tool (`lambda-machine/`)

Comparing the final proof against the early hand-written Elpi prototype (`lambda-machine/signature.elpi`, `lambda.elpi`, `certificates.elpi`):

- **What `lambda-machine` got completely right:**
  - It targeted the **exact logical fragment** ($\mathsf{HM}_n^\mu$: `mu : (term -> term) -> term`, unfolding `muC`, equational rewriting `rewE`, and $\mu$-extensionality `muextE` via `pi x\ ...`). `Inconsistency_N3.v` never needs any $\lambda$-calculus structure outside this fragment.
  - Using HOAS (`mu (x\ ...)` and `pi x\`) avoids all manual de Bruijn shifting and combinator compilation.
  - Separating the sound proof kernel (`lambda.elpi`) from proof-search certificates (`cert`) is the right architecture for mixing proof checking and search.
- **Why backward logic-programming search alone could not have found `Inconsistency_N3.v`:**
  1. **Cut invention:** Backward depth-limited search from `all x\ x == mu z\ z` cannot conjure a 4-way nested-$\mu$ cut (`A1..A4`) whose depth-2 bodies do not appear in the goal; higher-order logic variables explode immediately.
  2. **Rewriting engine:** Copy-clause backtracking (`rewE`) lacks a deterministic confluent TRS normalizer, a cut/transitivity rule, and hash-consed sharing across millions of terms.
  3. **Semantic guidance:** Identifying the 4-component `U–E–U` template required semantic countermodels (Vampire + the $R^2$ vs. $R^3$ barrier), outside pure proof search.
- **How `lambda-machine` could be generalized to reproduce/extend this:** Keep `lambda.elpi` as the HOAS proof-checking kernel (adding a transitivity/cut rule and Bekić mutual-fixpoint rule), add a deterministic $\mathsf{HM}_n$ TRS normalizer in Elpi, and drive it with a template-guided meet-in-the-middle `cert`/oracle backed by hash tables rather than chronological backtracking.
