# The Epoch-Level Baur-Strassen Principle for Communication Complexity and Exact Dense Linear Algebra Frontiers

## Executive Summary

We establish an **Epoch-Level Baur-Strassen Principle for Communication Complexity** and use it, together with a border-restriction specialization transfer lemma and the contact-tripod spectral machinery of Vassilevska Williams (Nov 25, 2026) and OpenAI (Nov 24, 2026), to determine the exact sequential word-I/O exponents, joint arithmetic-work and I/O Pareto frontiers, distributed communication lower bounds, and two-dimensional spatial energy bounds for the core problems of dense linear algebra over every field.

All lower bounds apply to **arbitrary fixed scalar straight-line programs** computing the target formal rational functions over any field $K$ (including $\operatorname{char} K = 2$ and small finite fields), permitting divisions by nonzero rational expressions, arbitrary nonlinear intermediates, arbitrary recomputation, and arbitrary repeated reads of input coordinates. Over infinite fields, the lower bounds also apply to the generic (and hence worst-case) cost of finite algebraic computation trees with zero-tests and data-dependent pivoting.

### Clear Separation of Unconditional Machinery vs. External Spectral Inputs

To maintain strict logical hygiene, we separate what is **completely unconditional** from what uses external spectral results:

1. **Unconditional Algebraic Theorems (zero spectral hypotheses):**
   - **Theorem 1 (Epoch-Level Baur-Strassen Tensor-Cover Principle):** Converts any $k$-epoch sequential straight-line rational program with fast memory $M$ (ports $\le 2M$ per epoch) and epoch arithmetic counts $w_1, \dots, w_k$ computing $f(u) \in K(u)$ into an exact $2k$-epoch strictly lower-triangular mixed $xy$-jet cover of $\big(\nabla_C f(u_0 + x\dot{u}_X + y\dot{u}_Y)\big)_{xy}$ by tensors $\beta_j^{\mathrm{fwd}}$ (format $\le (2M,2M,2M)$, rank $\le 2w_j$) and $\beta_j^{\mathrm{rev}}$ (format $\le (4M,4M,2M)$, rank $\le 6w_j$).
   - **Theorem 1B (Distributed Interleaved-Tape Reverse-Adjoint Cover):** For $P$ processors with arbitrary cyclic interactions, initial disjoint bank ownership $(I_i^X, I_i^Y, I_i^Z)$, receives $R_i$, sends $S_i$, and local work $W_i$, yields a strictly causal chronological mixed-jet cover of $(\nabla_Z f)_{xy}$ by $P$ tensors of format $(I_i^X + T_i,\, I_i^Y + T_i,\, I_i^Z + T_i)$ where $T_i = R_i + S_i$ and rank $\le 8 W_i$, including replicated inputs.
   - **Theorem 1C (Spatial 2D Reverse-Adjoint Reduction):** Converts any 2D spatial schedule for $f(A,B,C)$ with bounded external density, work $W$, and Manhattan word-distance energy $E$ (unbounded internal scratch allowed) into a formal spatial schedule for $\nabla_C f|_{C=C_0}$ on the exact same external sites with work $\le 5W$ and energy $2E$.
   - **Lemma 2 ($\varepsilon$-Specialization / Border-Restriction Transfer Lemma):** If a $\{0,1\}$-tensor $T_0$ is the $\varepsilon = 0$ specialization of $T(\varepsilon) \in \overline{K}[\varepsilon]^{d_1 \times d_2 \times d_3}$ and $T(\varepsilon)$ admits a tensor cover of formats $(a_{\nu,1}, a_{\nu,2}, a_{\nu,3})$ and ranks $\le R_\nu$ over $\overline{K}(\varepsilon)$, then **every** monotone, direct-sum-additive, multiplicative spectral point on **any** contact tripod over finite fields satisfies the exact zero-loss transport-concavity inequality for $T_0$.
   - **Proposition 4 (Single-RHS Linear Solve Barrier):** Proves unconditionally that for single-RHS linear solving $A^{-1} b$ (and its Baur-Strassen gradient $\nabla_{A,b}(c^T A^{-1} b)$), the mixed $xy$-jet has ordinary tensor rank at most $2n^2$ (respectively $8n^2$), showing that super-quadratic lower bounds for single-RHS $A^{-1} b$ lie strictly outside degree-2 mixed-jet and first-order Baur-Strassen methods.

2. **Exact Exponents and Frontiers (conditional on the published contact tripod and $\omega = 9/4$):**
   - Takes as external inputs: (i) the all-field square exponent $\omega = 9/4$ and spectral transport/convexity framework of OpenAI (Nov 24, 2026), and (ii) the simultaneous contact tripod (Lemma 3) and exact all-field rectangular arithmetic exponents $\omega(a,b,c)$ of Vassilevska Williams (Nov 25, 2026), together with the transport-concavity-minimax derivation from `dense-matmul-communication` (commit `9de4388b4e`).

---

## 1. Computational Models and Notation

Let $K$ be an arbitrary field. All models below count one element of $K$ per scalar word, disallow bit-packing, comparisons, value-dependent addresses (except where branching LUP upper bounds or infinite-field algebraic computation trees are explicitly discussed), and require **formal rational-function correctness** in $K(u_1, \dots, u_m)$ rather than pointwise equality over a finite field.

1. **Sequential Two-Level Scalar Memory Model:** Fast memory holds $M$ scalar words (with sufficient constant scratch for arithmetic when $M = O(1)$). Slow memory is unbounded. All inputs start in slow memory and all outputs end in slow memory. A fixed finite straight-line schedule executes scalar arithmetic gates ($+, -, \times, /$) on fast-resident words and scalar word transfers (reads and writes) between slow and fast memory. We write $Q$ for total transfers and $W$ for total arithmetic gates.
2. **Distributed Message-Passing Model:** $P$ processors execute a fixed chronological schedule of local scalar arithmetic gates and point-to-point scalar messages. Processor $i$ initially holds $I_i$ raw input coordinates (possibly replicated across processors), receives $R_i$ words, sends $S_i$ words, performs $W_i$ arithmetic gates, and produces $O_i$ final outputs. Write $T_i = R_i + S_i$ for total traffic of processor $i$. No load-balancing or local-capacity bound is assumed.
3. **Spatial 2D Grid Model:** Processors occupy sites of $\mathbb{Z}^2$. Each external input and output scalar is assigned to a prescribed site with at most $b_0$ external entries of each bank per site (no free input replicas). Total arithmetic work is $W$, word-distance energy is $E = \sum_{e} \Vert p(e) - q(e)\Vert_1$ over all scalar messages $e$, nearest-neighbor mesh time is $T_{\mathrm{mesh}}$, and distance-weighted causal depth is $D_{\mathrm{wire}}$. Lower bounds permit unbounded local scratch at every site.

For a rectangular shape $A = (a, b, c) \in \mathbb{R}_{\ge 0}^3$, write $v(A) = (b+c, a+c, a+b)$, $G(A) = \max_i v(A)_i$, and let $\omega(A) = \sup_{r>0} \frac{v(A) \cdot r}{D(r)}$ where $S(r) = \sum_{i=1}^3 r_i$, $h(r) = (\sum_{i=1}^3 1/r_i)^{-1}$, and $D(r) = S(r) - h(r)$. For $M = \Theta(n^\mu)$ ($\mu \ge 0$), recall from `dense-matmul-communication/README.md` the exact sequential I/O exponent of rectangular matrix multiplication:
$$
\mathcal{Q}(a,b,c;\mu) =
\begin{cases}
\mu + \omega(a - \mu/2,\, b - \mu/2,\, c - \mu/2), & \mu \le 2\min(a,b,c),\\
G(a,b,c), & \mu \ge 2\min(a,b,c),
\end{cases}
$$
and from `dense-matmul-communication/joint/README.md` the exact joint work-I/O feasible region: for $0 \le \mu \le G(A)$, traffic exponent $\gamma \ge G(A)$ and work exponent $\tau$ are simultaneously feasible (to arbitrary positive slack) iff there exists $A = B + C$ with $B, C \ge 0$ such that
$$
\max_i v(B)_i \le \mu, \qquad \omega(C) \le \gamma - \mu, \qquad \omega(B) + \omega(C) \le \tau. \tag{J}
$$
For square shape $A = (1,1,1)$ this simplifies to $\mathcal{Q}(1,1,1;\mu) = \max(2, 9/4 - \mu/8)$ and finite lower bound $Q = \Omega(n^2 + n^{9/4}/M^{1/8})$, with $\gamma = \max(2, 9/4 - \mu/8)$ and $\tau = 9/4$ simultaneously attainable.

---

## 2. Theorem 1: The Epoch-Level Baur-Strassen Principle

### 2.1 Sequential Two-Level Epoch Decomposition and Reverse-Adjoint System

**Theorem 1 (Epoch-Level Baur-Strassen Tensor-Cover Principle).**
*Let $K$ be any field, and let $\mathcal{P}$ be a fixed finite straight-line program in the two-level scalar memory model with fast memory capacity $M$, total word transfers $Q$, and total arithmetic gates $W$, computing a formal rational function $f(u) \in K(u_1, \dots, u_m)$ (or a scalar linear combination of its outputs). Partition the execution into $k \le 1 + \lfloor Q/M \rfloor$ chronological epochs $E_1, \dots, E_k$, each performing at most $M$ slow-memory word transfers and $w_j$ arithmetic gates ($\sum_{j=1}^k w_j = W$).*

*Let $u_0 \in \overline{K}^m$ be any basepoint avoiding the zero locus of every nonzero denominator gate of $\mathcal{P}$, and consider any affine perturbation $u(x, y) = u_0 + x \dot{u}_X + y \dot{u}_Y$ in $\overline{K}[x, y]/(x^2, y^2)^m$ where $\dot{u}_X$ is linear in a vector $X \in \overline{K}^{d_X}$ and $\dot{u}_Y$ is linear in a vector $Y \in \overline{K}^{d_Y}$. Let $C \subseteq \{1, \dots, m\}$ be any subset of input coordinates.*

*Then the mixed $xy$-coefficient of the $C$-gradient evaluated at $u(x,y)$,*
$$
\mathcal{G}(X, Y) := \Big[xy\Big]\, \nabla_C f\big(u_0 + x \dot{u}_X + y \dot{u}_Y\big) \;\in\; \overline{K}^{|C|},
$$
*is an exact linear restriction of a direct sum of $2k$ tensors over $\overline{K}$,*
$$
\mathcal{G}(X, Y) = \sum_{j=1}^k \Big( W_j^{\mathrm{fwd}} \beta_j^{\mathrm{fwd}}\big(U_j^{\mathrm{fwd}} X,\, V_j^{\mathrm{fwd}} Y\big) \;+\; W_j^{\mathrm{rev}} \beta_j^{\mathrm{rev}}\big(U_j^{\mathrm{rev}} X,\, V_j^{\mathrm{rev}} Y\big) \Big), \tag{BS-1}
$$
*such that for every $j \in \{1, \dots, k\}$:*
1. *$\beta_j^{\mathrm{fwd}}$ has format at most $(2M,\, 2M,\, 2M)$ and tensor rank $R(\beta_j^{\mathrm{fwd}}) \le 2 w_j^{\mathrm{nonlin}} \le 2 w_j$;*
2. *$\beta_j^{\mathrm{rev}}$ has format at most $(4M,\, 4M,\, 2M)$ and tensor rank $R(\beta_j^{\mathrm{rev}}) \le 6 w_j^{\mathrm{nonlin}} \le 6 w_j$,*
*where $w_j^{\mathrm{nonlin}}$ is the number of multiplication and division gates in epoch $j$. Epochs with $w_j^{\mathrm{nonlin}} = 0$ have $\beta_j^{\mathrm{fwd}} = \beta_j^{\mathrm{rev}} = 0$ and may be omitted.*

**Proof.**

**Step 1 (Epoch DAG with exact intra-epoch wiring).**
Cut the chronological operation tape immediately after every $M$ slow-memory word transfers, yielding $k \le 1 + \lfloor Q/M \rfloor$ epochs $E_1, \dots, E_k$. Within epoch $j$, let $r_j$ and $s_j$ be the numbers of slow-memory reads and writes, so $r_j + s_j \le M$.

Define the node set $V = V_{\mathrm{in}} \sqcup \bigsqcup_{j=1}^k O_j$ of the epoch-level DAG as follows:
- $V_{\mathrm{in}} = \{1, \dots, m\}$ represents the $m$ external input coordinates $u_1, \dots, u_m$.
- For each epoch $j$, if a slow-memory read in $E_j$ reads a value written to slow memory *earlier in the same epoch $E_j$*, wire that read directly to its internal producer inside $E_j$ (costing zero external ports and zero arithmetic gates). The remaining **incoming ports** $I_j$ of $E_j$ consist of the at most $M$ fast-memory words resident at the start of $E_j$, together with the at most $r_j$ slow-memory reads whose producer lies in $V_{\mathrm{in}} \cup \bigcup_{j' < j} O_{j'}$. Hence $u_j := |I_j| \le M + r_j \le 2M$.
- The **outgoing ports** $O_j$ of $E_j$ consist of the at most $M$ fast-memory words resident at the end of $E_j$, together with the at most $s_j$ slow-memory writes performed during $E_j$. Hence $v_j := |O_j| \le M + s_j \le 2M$.
- Each incoming port $p \in I_j$ has a unique chronological source node $\pi(j, p) \in V_{\mathrm{in}} \cup \bigcup_{j' < j} O_{j'}$. Multiple ports (within one epoch or across distinct epochs) may point to the same source node $q$; this models arbitrary repeated reads and recomputation.
- Hardcoded constants of $K$ are internal to the straight-line program $F_j$ of epoch $j$ and require no ports.
- Without loss of generality, the final scalar output $f$ is a designated node $q_{\mathrm{out}} \in O_k$ (if $f$ is a constant linear combination $\sum_t \alpha_t q_t$ of multiple outputs, initialize $\bar{q}_t$ to $\alpha_t$ in Step 2 below).

Thus the forward execution satisfies $\mathrm{val}(O_j) = F_j(\mathrm{val}(\pi(j, \cdot)))$ for $j = 1, \dots, k$, where $F_j : K^{u_j} \to K^{v_j}$ is computed by the $w_j$ arithmetic gates of epoch $j$.

**Step 2 (Exact epoch-level reverse-adjoint system and denominator preservation).**
For every node $q \in V$, define its formal adjoint $\bar{q} \in K(u_1, \dots, u_m)$ in reverse epoch order $j = k, k-1, \dots, 1$:
$$
\bar{q} = \delta_{q, q_{\mathrm{out}}} + \sum_{j=1}^k \sum_{\substack{p \in I_j \\ \pi(j, p) = q}} \bar{I}_{j, p}, \qquad \bar{I}_j := G_j(I_j, \bar{O}_j) := \big(DF_j(I_j)\big)^T \bar{O}_j \in K(u)^{u_j}, \tag{BS-2}
$$
where $I_j = \mathrm{val}(\pi(j, \cdot))$, $\bar{O}_j = (\bar{q})_{q \in O_j}$, and $DF_j(I_j) \in K(u)^{v_j \times u_j}$ is the formal Jacobian of $F_j$. Because every $\pi(j'', p) \in O_j$ satisfies $j'' > j$, the vector $\bar{O}_j$ depends only on $\delta_{q, q_{\mathrm{out}}}$ and on $\bar{I}_{j''}$ for $j'' > j$. By the formal multivariate chain rule in $K(u_1, \dots, u_m)$ (valid in every characteristic without division by any integer), reverse induction yields $\bar{q} = \partial f / \partial q$ for every node $q \in V$, and in particular for every external input coordinate $i \in C \subseteq V_{\mathrm{in}}$:
$$
\frac{\partial f}{\partial u_i} = \bar{u}_i = \sum_{j=1}^k \sum_{\substack{p \in I_j \\ \pi(j, p) = i}} \bar{I}_{j, p}. \tag{BS-3}
$$
Notice how repeated reads of $u_i$ across multiple epochs appear simply as a finite linear sum of reverse-epoch outgoing ports.

Now verify **denominator preservation** at $u_0$: inside epoch $j$, list its $w_j$ gates as $g_1, \dots, g_{w_j}$. Classical reverse-mode differentiation (Baur-Strassen 1983) constructs a straight-line program $\overline{\mathcal{P}}_j$ taking $(I_j, \bar{O}_j)$ and outputting $\bar{I}_j = G_j(I_j, \bar{O}_j)$ as follows:
1. Replay $g_1, \dots, g_{w_j}$ forward from $I_j$ (at most $w_j^{\mathrm{nonlin}}$ nonlinear gates).
2. Initialize local adjoints $\bar{g}_t$ from $\bar{O}_j$ (or $0$).
3. For $t = w_j, \dots, 1$:
   - $g_t = a \pm b$: $\bar{a} \mathrel{+}= \bar{g}_t$, $\bar{b} \mathrel{\pm}= \bar{g}_t$ ($0$ nonlinear gates).
   - $g_t = a \cdot b$: $\bar{a} \mathrel{+}= \bar{g}_t \cdot b$, $\bar{b} \mathrel{+}= \bar{g}_t \cdot a$ ($2$ multiplications).
   - $g_t = a / b$: set $\tau = \bar{g}_t / b$, then $\bar{a} \mathrel{+}= \tau$ and $\bar{b} \mathrel{-}= \tau \cdot g_t$ ($1$ division and $1$ multiplication, using ONLY the denominator $b$!).

Critical observations:
- **Zero new denominators:** Every division in $\overline{\mathcal{P}}_j$ divides by an existing primal denominator $b$, which is nonzero at $u_0$. Hence every $F_j$ and $G_j$ is regular at the primal-adjoint basepoint $(I_{j,0}, \bar{O}_{j,0}) \in \overline{K}^{u_j + v_j}$, in **every characteristic** (including $\operatorname{char} K = 2$, where $- = +$ and no division by $2$ ever occurs).
- **No fast-memory constraint needed for $\overline{\mathcal{P}}_j$:** Even if $w_j \gg M$, $\overline{\mathcal{P}}_j$ is used purely algebraically to bound the tensor rank of $\beta_j^{\mathrm{rev}}$; we never execute $\overline{\mathcal{P}}_j$ inside $M$ fast words!
- **Exact nonlinear gate count:** $\overline{\mathcal{P}}_j$ has at most $w_j^{\mathrm{nonlin}} + 2 w_j^{\mathrm{nonlin}} = 3 w_j^{\mathrm{nonlin}}$ nonlinear gates.

**Step 3 (Strict lower-triangular $2k$-epoch mixed $xy$-jet expansion).**
Work in the ring $R = \overline{K}[x, y] / (x^2, y^2)$. Every element $a \in R$ decomposes uniquely as $a = a_0 + x a_x + y a_y + xy a_{xy}$. Every unit $b \in R$ (i.e., $b_0 \ne 0$) is invertible in $R$ via $b^{-1} = b_0^{-1} - x b_0^{-2} b_x - y b_0^{-2} b_y + xy(2 b_0^{-3} b_x b_y - b_0^{-2} b_{xy})$ (or equivalently, $z = a/b$ satisfies $z_{xy} = b_0^{-1}(a_{xy} - z_0 b_{xy} - b_x z_y - b_y z_x)$, which holds in every characteristic including $\operatorname{char} K = 2$).

Order the $2k$ blocks strictly chronologically as:
$$
\underbrace{E_1, E_2, \dots, E_k}_{\text{forward epochs}}, \qquad \underbrace{\overline{E}_k, \overline{E}_{k-1}, \dots, \overline{E}_1}_{\text{reverse epochs}}.
$$
Note carefully that every forward epoch $E_j$ strictly precedes every reverse epoch $\overline{E}_{j'}$! Thus when $\overline{E}_j$ runs, BOTH its primal input vector $I_j$ (computed during $E_1, \dots, E_{j-1}$ or $V_{\mathrm{in}}$) AND its adjoint input vector $\bar{O}_j$ (assembled linearly from $\delta_{q, q_{\mathrm{out}}}$ and $\bar{I}_{j''}$ for $j'' > j$, computed during $\overline{E}_k, \dots, \overline{E}_{j+1}$) are strictly earlier in the ordering!

Expand each regular rational map $F_j(I_j)$ and $G_j(I_j, \bar{O}_j)$ in $R$:
1. At $V_{\mathrm{in}}$, $(u)_{xy} = 0$, $(u)_x = \dot{u}_X$ (linear in $X$), and $(u)_y = \dot{u}_Y$ (linear in $Y$).
2. For each forward epoch $E_j$ ($j = 1, \dots, k$), treating the $u_j \le 2M$ coordinates of $I_j$ as independent variables at basepoint $I_{j,0}$:
   $$
   (O_j)_{xy} = L_j^{\mathrm{fwd}} (I_j)_{xy} + \beta_j^{\mathrm{fwd}}\big((I_j)_x,\, (I_j)_y\big),
   $$
   where $L_j^{\mathrm{fwd}} = DF_j(I_{j,0})$ is constant over $\overline{K}$, and $\beta_j^{\mathrm{fwd}} : \overline{K}^{u_j} \times \overline{K}^{u_j} \to \overline{K}^{v_j}$ has format $(u_j, u_j, v_j) \le (2M, 2M, 2M)$.
   By induction, $(I_j)_x = U_j^{\mathrm{fwd}} X$ and $(I_j)_y = V_j^{\mathrm{fwd}} Y$ are fixed $\overline{K}$-linear maps of $X$ and $Y$.
   Running the local mixed-jet propagation through the $w_j$ gates of $F_j$ with $(I_j)_{xy} = 0$: additions/subtractions create $0$ fresh rank-1 products; each multiplication $z = ab$ creates $a_x b_y + a_y b_x$ ($\le 2$ rank-1 products of linear forms in $((I_j)_x, (I_j)_y)$); each division $z = a/b$ creates $-b_0^{-1}(b_x z_y + b_y z_x)$ ($\le 2$ rank-1 products). Linear propagation to $O_j$ preserves rank-1 terms. Thus $R(\beta_j^{\mathrm{fwd}}) \le 2 w_j^{\mathrm{nonlin}} \le 2 w_j$.
3. For each reverse epoch $\overline{E}_j$ ($j = k, \dots, 1$), the incoming port vector $J_j = (I_j, \bar{O}_j)$ has length $u_j + v_j \le 4M$, and the outgoing port vector $\bar{I}_j = G_j(J_j)$ has length $u_j \le 2M$. Since $\delta_{q, q_{\mathrm{out}}}$ is constant (zero $x, y, xy$ parts), by reverse induction $(J_j)_x = U_j^{\mathrm{rev}} X$ and $(J_j)_y = V_j^{\mathrm{rev}} Y$ are fixed $\overline{K}$-linear maps of $X$ and $Y$, and:
   $$
   (\bar{I}_j)_{xy} = L_j^{\mathrm{rev}, 1} (I_j)_{xy} + L_j^{\mathrm{rev}, 2} (\bar{O}_j)_{xy} + \beta_j^{\mathrm{rev}}\big((J_j)_x,\, (J_j)_y\big),
   $$
   where $\beta_j^{\mathrm{rev}} : \overline{K}^{u_j + v_j} \times \overline{K}^{u_j + v_j} \to \overline{K}^{u_j}$ has format $(u_j + v_j, u_j + v_j, u_j) \le (4M, 4M, 2M)$. Applying the same local mixed-jet gate bound to $\overline{\mathcal{P}}_j$ (which has at most $3 w_j^{\mathrm{nonlin}}$ nonlinear gates) gives $R(\beta_j^{\mathrm{rev}}) \le 6 w_j^{\mathrm{nonlin}} \le 6 w_j$.

Stacking all mixed vectors in the strict chronological order
$$
\mathbf{m} = \big((O_1)_{xy}, \dots, (O_k)_{xy},\; (\bar{I}_k)_{xy}, \dots, (\bar{I}_1)_{xy}\big)
$$
gives $\mathbf{m} = A \mathbf{m} + \mathbf{b}$ where $A$ is **strictly lower block-triangular** (hence $I - A$ is invertible over $\overline{K}$), and $\mathbf{b}$ stacks the fresh sources $\beta_j^{\mathrm{fwd}}(U_j^{\mathrm{fwd}} X, V_j^{\mathrm{fwd}} Y)$ and $\beta_j^{\mathrm{rev}}(U_j^{\mathrm{rev}} X, V_j^{\mathrm{rev}} Y)$. Solving $\mathbf{m} = (I - A)^{-1} \mathbf{b}$ and applying the linear assembly map (BS-3) restricted to $C$ yields (BS-1). $\square$

---

### 2.2 Distributed Interleaved-Tape Reverse-Adjoint Theorem

**Theorem 1B (Distributed Reverse-Adjoint Cover with Cyclic Interactions).**
*Consider a $P$-processor distributed schedule computing $f(u) \in K(u)$ with arbitrary cyclic processor interactions, local arithmetic counts $W_i$, receives $R_i$, sends $S_i$, and initial ownership sets $I_i$ partitioned into disjoint banks $I_i = I_i^X \sqcup I_i^Y \sqcup I_i^Z$ (allowing arbitrary initial replication across processors). Suppose the perturbation $u(x,y) = u_0 + x \dot{u}_X + y \dot{u}_Y$ avoids all primal denominators, with $\dot{u}_X$ supported only on the $X$-bank, $\dot{u}_Y$ supported only on the $Y$-bank, and the target gradient $\nabla_Z f$ taken only on the $Z$-bank.*

*Then $\mathcal{G}(X, Y) = [xy] \nabla_Z f(u_0 + x\dot{u}_X + y\dot{u}_Y)$ is an exact linear restriction of a direct sum $\bigoplus_{i=1}^P \widetilde{\beta}_i$ of $P$ tensors over $\overline{K}$ where, writing $T_i := R_i + S_i$:*
$$
\operatorname{format}(\widetilde{\beta}_i) \le \big(I_i^X + T_i,\;\; I_i^Y + T_i,\;\; I_i^Z + T_i\big), \qquad R(\widetilde{\beta}_i) \le 8 W_i. \tag{BS-dist}
$$

**Proof.**
Index all global events (local gates and point-to-point messages) chronologically as $t = 1, \dots, \mathcal{T}$. Construct the exact global reverse-adjoint schedule by reversing time: every forward local gate at time $t$ on processor $i$ induces its $O(1)$ reverse-adjoint gates on processor $i$ at reverse timestamp $2\mathcal{T} + 1 - t$ (at most $3 W_i^{\mathrm{nonlin}}$ reverse-pass nonlinear gates, totaling $\le 4 W_i^{\mathrm{nonlin}}$ combined nonlinear gates on processor $i$); every forward message $e$ sent from processor $i$ to $i'$ at time $t$ induces one reverse-adjoint message $\bar{e}$ sent from $i'$ back to $i$ at time $2\mathcal{T} + 1 - t$.

Take processor $i$'s **entire combined forward+reverse interleaved tape** as one block, treating every individual incoming message event (forward receive or reverse receive) as an independent local port with its global timestamp:
- **Incoming ports of processor $i$:** forward initial inputs $I_i^X, I_i^Y, I_i^Z$; $R_i$ forward receives; initial adjoint seed(s) $\delta_{q, q_{\mathrm{out}}}$ (constants: zero $x,y,xy$ parts); and $S_i$ reverse receives (adjoints of processor $i$'s forward sends).
- **Outgoing ports of processor $i$:** $S_i$ forward sends; $R_i$ reverse sends (adjoints of processor $i$'s forward receives); and the $I_i^Z$ local gradient outputs on processor $i$'s $Z$-entries. (The forward final output $q_{\mathrm{out}}$ does not feed its mixed value into any reverse gate because the initial adjoint is constant $1$, so it need not be included in mode 3.)

Check the effective dimensions of processor $i$'s combined bilinear source $\widetilde{\beta}_i$:
- Mode 1 ($x$-variation bank): $I_i^Y$ and $I_i^Z$ have zero $x$-part, and constants have zero $x$-part. Only $I_i^X$, the $R_i$ forward receives, and the $S_i$ reverse receives can carry nonzero $x$-parts, giving $d_{i1} \le I_i^X + R_i + S_i = I_i^X + T_i$.
- Mode 2 ($y$-variation bank): symmetrically, only $I_i^Y$, the $R_i$ forward receives, and the $S_i$ reverse receives carry nonzero $y$-parts, giving $d_{i2} \le I_i^Y + T_i$.
- Mode 3 (mixed $xy$-outputs): $S_i$ forward sends, $R_i$ reverse sends, and $I_i^Z$ local $\nabla_Z f$ outputs, giving $d_{i3} \le I_i^Z + T_i$.
- Rank: processor $i$'s combined forward+reverse tape executes at most $4 W_i^{\mathrm{nonlin}}$ nonlinear gates, so $R(\widetilde{\beta}_i) \le 8 W_i^{\mathrm{nonlin}} \le 8 W_i$.

**Causality under cycles:** Every forward send at time $t$ depends only on initial inputs and forward receives at times $< t$; every reverse send at time $\bar{t} = 2\mathcal{T} + 1 - t$ depends only on forward values at times $\le t < \bar{t}$ and reverse receives at times $< \bar{t}$. Wiring each receive port to its matching earlier send port yields a **strictly lower-triangular** linear system in chronological event order across all $2\mathcal{T}$ timestamps, regardless of cycles in the processor communication graph. Finally, if an input coordinate $u_q$ in the $Z$-bank was initially replicated on multiple processors, its true partial derivative $\partial f / \partial u_q$ is the linear sum of the local outputs $\bar{u}_q$ across those processors, absorbed into the outer linear restriction maps with zero extra communication. $\square$

---

### 2.3 Spatial 2D Reverse-Adjoint Reduction

**Theorem 1C (Spatial 2D Reverse-Adjoint Reduction).**
*Let $\mathcal{P}$ be a fixed formal scalar spatial schedule on $\mathbb{Z}^2$ with bounded external density $b_0$, arithmetic work $W$, and Manhattan word-distance energy $E$, computing $f(A, B, C) \in K(A, B, C)$ where $A, B, C$ occupy prescribed grid sites. Let $L = K(C_0)$ be the purely transcendental extension generated by independent indeterminates $C_0$ matching the shape of $C$. Then there exists a formal spatial schedule $\mathcal{P}'$ over $L$ computing $\nabla_C f(A, B, C)|_{C=C_0}$ with inputs $(A, B)$ on their exact original sites and output $\nabla_C f|_{C=C_0}$ on the exact original $C$-sites (preserving external density $b_0$), using arithmetic work at most $5W$ and word-distance energy $2E$ (with unbounded local scratch).*

**Proof.**
Over $L(A, B) = K(C_0, A, B)$, every nonzero rational denominator $v(A, B, C) \in K(A, B, C)$ remains nonzero at $C = C_0$. Execute $\mathcal{P}$ forward on $(A, B, C_0)$ (work $W$, energy $E$), retaining all local intermediate gate values in local scratch at their producing sites. Then run the exact chronological reverse-adjoint sweep: seed the output site(s) with constant $1$, prune the primal scalar SSA graph to ancestors of the output (treating copies, sends, and receives as unary identity nodes so adjoint fanout sums add at most $B + 1 \le W + 1$ additions, independent of message count), replace each local gate by its $\le 3$ reverse arithmetic operations (using the exact division rule $\tau = \bar{g}/b, \bar{a} \mathrel{+}= \tau, \bar{b} \mathrel{-}= \tau \cdot g$ with zero new denominators), and for every forward message from site $p$ to site $q$ send one reverse adjoint message from $q$ back to $p$ of identical Manhattan length $\Vert p - q\Vert_1$. At termination, each original $C$-site holds $\partial f / \partial C_{ji}|_{C=C_0}$. Total work is at most $5W + 1 = O(W)$, and total energy is $E + E = 2E$. $\square$

---

## 3. Lemma 2: The $\varepsilon$-Specialization (Border-Restriction) Transfer Lemma

To handle problems like matrix powering $A^k$ ($k \ge 3$) and spatial layouts of $\det(A)$ where the cleanest algebraic embedding occurs at a special basepoint $A_0^*$ that might lie on a denominator zero locus of an adversarial program $\mathcal{P}$, we perturb $A_0 = A_0^* + \varepsilon G$ over $L = \overline{K(G)}(\varepsilon)$ and remove $\varepsilon$ without ANY loss in the spectral inequality.

**Lemma 2 ($\varepsilon$-Specialization / Border-Restriction Transfer Lemma).**
*Let $\mathcal{F}$ be an algebraically closed field and let $L = \mathcal{F}(\varepsilon)$. Let $T_0 \in \{0, 1\}^{d_1 \times d_2 \times d_3}$ be an integral tensor (in particular, $T_0 = \langle N_1, N_2, N_3 \rangle$) that is the $\varepsilon = 0$ specialization of a polynomial-entry tensor $T(\varepsilon) \in \mathcal{F}[\varepsilon]^{d_1 \times d_2 \times d_3}$. Suppose over $L = \mathcal{F}(\varepsilon)$ there is an exact tensor restriction*
$$
T(\varepsilon) = \sum_{\nu=1}^k W_\nu(\varepsilon)\, \beta_\nu(\varepsilon)\big(U_\nu(\varepsilon) \cdot,\, V_\nu(\varepsilon) \cdot\big),
$$
*where each $\beta_\nu(\varepsilon)$ has format $(a_{\nu, 1}, a_{\nu, 2}, a_{\nu, 3})$ and tensor rank $\le R_\nu$ over $L$. Then for every contact tripod over finite fields (in particular Vassilevska Williams, Lemma 3) and every pair of positive arm vectors $0 < u \le r$ with $\theta = D(u)/D(r) \in (0, 1]$,*
$$
\phi_r(T_0) \;\le\; \sum_{\nu=1}^k \left(\prod_{i=1}^3 a_{\nu, i}^{(r_i - u_i)/D(r)}\right) R_\nu^\theta. \tag{BS-eps}
$$
*By continuity, (BS-eps) also holds at $u = 0$ ($\theta = 0$).*

**Proof.**
Write out the finite system of rational functions in $\mathcal{F}(\varepsilon)$ appearing in $U_\nu, V_\nu, W_\nu$ and in the rank-$R_\nu$ decompositions $\beta_\nu(\varepsilon) = \sum_{t=1}^{R_\nu} x_{\nu,t}(\varepsilon) \otimes y_{\nu,t}(\varepsilon) \otimes z_{\nu,t}(\varepsilon)$. Let $e \ge 0$ be the maximum pole order at $\varepsilon = 0$ among all these finitely many rational functions. Multiplying each of $U_\nu, V_\nu, W_\nu, x_{\nu,t}, y_{\nu,t}, z_{\nu,t}$ by $\varepsilon^e$ clears all poles at $\varepsilon = 0$, placing every entry in the discrete valuation ring $\mathcal{O} = \mathcal{F}[\varepsilon]_{(\varepsilon)}$ (rational functions whose denominators are nonzero at $\varepsilon = 0$), and yielding the exact identity over $\mathcal{O}$:
$$
\varepsilon^{6e} T(\varepsilon) = \sum_{\nu=1}^k \widetilde{W}_\nu(\varepsilon)\, \widetilde{\beta}_\nu(\varepsilon)\big(\widetilde{U}_\nu(\varepsilon) \cdot,\, \widetilde{V}_\nu(\varepsilon) \cdot\big).
$$
Fix any integer $N \ge 1$ and set $D_N := 6eN + 1$. Take the $N$-th tensor power of the identity over $\mathcal{O}$ and reduce modulo $\varepsilon^{D_N}$ into the truncated polynomial algebra $A_N := \mathcal{F}[\varepsilon]/(\varepsilon^{D_N})$ (every denominator nonzero at $\varepsilon = 0$ is a unit in $A_N$). Since $\varepsilon^{6eN} T(\varepsilon)^{\otimes N} \equiv \varepsilon^{6eN} T_0^{\otimes N} \pmod{\varepsilon^{D_N}}$, extracting the coefficient of $\varepsilon^{6eN}$ via the $\mathcal{F}$-linear functional $\lambda : A_N \to \mathcal{F}$ recovers **$T_0^{\otimes N}$ identically** on the left-hand side.

On the right-hand side, the sum ranges over tuples $\boldsymbol{\nu} = (\nu_1, \dots, \nu_N) \in \{1, \dots, k\}^N$. For each $\boldsymbol{\nu}$, viewing $A_N \cong \mathcal{F}^{D_N}$ in the monomial basis $\{1, \varepsilon, \dots, \varepsilon^{D_N - 1}\}$, the $A_N$-bilinear map $\mathcal{B}_{\boldsymbol{\nu}} := \bigotimes_{j=1}^N \widetilde{\beta}_{\nu_j}(\varepsilon)$ becomes an $\mathcal{F}$-tensor of:
- **format** $\big(D_N \prod_{j=1}^N a_{\nu_j, 1},\; D_N \prod_{j=1}^N a_{\nu_j, 2},\; D_N \prod_{j=1}^N a_{\nu_j, 3}\big)$;
- **$\mathcal{F}$-rank** at most $D_N^2 \prod_{j=1}^N R_{\nu_j}$, because every $A_N$-rank-1 summand restricts from the algebra multiplication tensor $\mu_{A_N}$, whose $\mathcal{F}$-rank is at most $\binom{D_N+1}{2} \le D_N^2$ over every field (explicit Cauchy convolution without interpolation).

The outer maps $X \mapsto (\bigotimes_j \widetilde{U}_{\nu_j}) X$, $Y \mapsto (\bigotimes_j \widetilde{V}_{\nu_j}) Y$, and $w \mapsto \lambda((\bigotimes_j \widetilde{W}_{\nu_j}) w)$ are $\mathcal{F}$-linear, giving an exact $\mathcal{F}$-linear restriction from $\bigoplus_{\boldsymbol{\nu}} \mathcal{B}_{\boldsymbol{\nu}}$ to $T_0^{\otimes N}$ with explicit rank decompositions.

The finitely many entries of these matrices and rank-1 vectors generate a finite-type $\mathbb{Z}$-subalgebra $R_0 \subset \mathcal{F}$. By Zariski's Lemma, any maximal ideal $\mathfrak{m} \subset R_0$ has a finite residue field $\mathbb{F}_q = R_0 / \mathfrak{m}$. Reducing modulo $\mathfrak{m}$ preserves the integral target $T_0^{\otimes N}$ and all format and rank bounds. Applying the contact tripod over $\overline{\mathbb{F}_q}$ at $0 < u \le r$ (using the rank bound at $u$ and transporting each leg $i$ by $r_i - u_i$, as in `dense-matmul-communication` Section 2) gives:
$$
\phi_r(T_0)^N = \phi_r(T_0^{\otimes N}) \;\le\; \sum_{\boldsymbol{\nu} \in [k]^N} \left(\prod_{i=1}^3 \Big(D_N \prod_{j=1}^N a_{\nu_j, i}\Big)^{(r_i - u_i)/D(r)}\right) \left(D_N^2 \prod_{j=1}^N R_{\nu_j}\right)^\theta
$$
$$
= D_N^{S(r-u)/D(r) + 2\theta} \left[\sum_{\nu=1}^k \left(\prod_{i=1}^3 a_{\nu, i}^{(r_i - u_i)/D(r)}\right) R_\nu^\theta\right]^N.
$$
Taking $N$-th roots and letting $N \to \infty$, since $D_N = 6eN + 1$ grows only linearly in $N$, the prefactor $D_N^{(S(r-u)/D(r) + 2\theta)/N} \to 1$, establishing (BS-eps). $\square$

### 3.1 Master Spectral Corollary (Combining Theorems 1, 1B, and Lemma 2)

Combining Theorem 1 with Zariski finite-field reduction (or Lemma 2 when an $\varepsilon$-perturbation is used) and the transport + concavity inequality of `dense-matmul-communication` Section 2 yields, for every target problem whose mixed $xy$-jet (or $C$-gradient mixed $xy$-jet) embeds $\langle N_1, N_2, N_3 \rangle$ and for every $0 < u \le r$ ($\theta = D(u)/D(r)$):
$$
\exp\!\left(\frac{v(\log N) \cdot r}{D(r)}\right) \;\le\; (4M)^{S(r-u)/D(r)} \sum_{\nu=1}^{2k} R_\nu^\theta \;\le\; (4M)^{S(r-u)/D(r)} (2k)^{1-\theta} (8W)^\theta, \tag{M-seq}
$$
where $k \le 1 + Q/M$ and $\sum_{\nu=1}^{2k} R_\nu \le 8W$. By the exact minimax + triangle-repair argument of `dense-matmul-communication` Section 2 (which requires only (M-seq) and compulsory I/O $Q = \Omega(n^{G(A)})$), any problem satisfying (M-seq) and $Q = \Omega(n^{G(A)})$ obeys:
- **Sequential I/O lower bound:** $\Omega(n^{\mathcal{Q}(a,b,c;\mu)})$ (and finite square lower bound $Q = \Omega(N^2 + N^{9/4}/M^{1/8})$);
- **Joint work-I/O lower bound:** necessity of condition (J) in `dense-matmul-communication/joint/README.md`!

Similarly, Theorem 1B + contact tripod transport at $u = 0$ yields the **distributed lower bound**:
$$
\sum_{i=1}^P \prod_{j=1}^3 \big(I_i^{(j)} + T_i\big)^{r_j / D(r)} \;\ge\; \prod_{j=1}^3 S_j^{r_j / D(r)} \qquad (\forall r > 0), \tag{M-dist}
$$
where $(S_1, S_2, S_3) = (N_1 N_2, N_2 N_3, N_3 N_1)$ (aligned to the three banks $X, Y, Z$). For square shape $N_1 = N_2 = N_3 = m$ at $r = (1,1,1)$ ($D(r) = 8/3$, $r_j/D(r) = 3/8$), if processor $i$ initially holds at most $B$ total entries across the three disjoint banks ($I_i^X + I_i^Y + I_i^Z \le B$), then AM-GM gives $\prod_{j=1}^3 (I_i^{(j)} + T_i) \le (B/3 + T_i)^3$, hence
$$
m^{9/4} \le P \Big(\tfrac{B}{3} + \max_i T_i\Big)^{9/8} \implies \max_{1 \le i \le P} (R_i + S_i) \;\ge\; \frac{m^2}{P^{8/9}} - \frac{B}{3}. \tag{M-dist-sq}
$$
(If $B$ bounds each bank individually, replace $B/3$ by $B$.)

---

## 4. Theorem 2: Exact Frontiers for All Core Dense Linear Algebra Problems

We now apply Theorems 1, 1B, 1C and Lemma 2 to all seven core dense linear algebra problems, auditing every basepoint, characteristic, upper-bound recurrence, and model boundary.

### 4.1 Scalar Trace Contraction $\operatorname{tr}(ABC)$ for All Rectangular Shapes

Let $A \in K^{N_1 \times N_2}$, $B \in K^{N_2 \times N_3}$, $C \in K^{N_3 \times N_1}$ with $N_1 = \lceil n^a \rceil, N_2 = \lceil n^b \rceil, N_3 = \lceil n^c \rceil$ ($a,b,c \ge 0$), and $f(A, B, C) = \operatorname{tr}(ABC)$.

- **Lower bounds:** For **any** basepoint $(A_0, B_0, C_0)$ avoiding all denominators of $\mathcal{P}$, since $\operatorname{tr}(ABC)$ is linear in $C$, $\frac{\partial}{\partial C_{ji}} \operatorname{tr}(ABC) = (AB)_{ij}$ identically (independent of $C_0$). Substituting $A = A_0 + xX, B = B_0 + yY, C = C_0$ gives $[xy] \nabla_C f = (XY)^T = \langle N_1, N_2, N_3 \rangle$. Every entry of $A, B, C$ has a nonzero formal partial derivative, so compulsory reads alone force $Q \ge N_1 N_2 + N_2 N_3 + N_3 N_1 = \Omega(n^{G(a,b,c)})$. Applying Theorem 1 and (M-seq):
  1. **Exact sequential I/O exponent:** $\mathcal{Q}_{\operatorname{tr}(ABC)}(a, b, c; \mu) = \mathcal{Q}(a, b, c; \mu)$ for all $a, b, c, \mu \ge 0$ (square: $Q = \Omega(n^2 + n^{9/4}/M^{1/8})$).
  2. **Exact joint work-I/O Pareto frontier:** $(\gamma, \tau)$ is feasible iff (J) holds for $(a, b, c; \mu)$, including the exact strict work-I/O incompatibility on every nonsquare interior shape (e.g., for $(2,1,1)$ at $\mu = 1$: optimal traffic exponent is $73/24$, forcing work exponent $19/6 > 25/8 = \omega(2,1,1)$).
  3. **Distributed lower bound:** (M-dist) holds for all $r > 0$; for square $n \times n$ matrices with total initial ownership $\le B$, $\max_i (R_i + S_i) \ge n^2/P^{8/9} - B/3$.
  4. **Spatial 2D energy and work-energy:** Sort $(N_1, N_2, N_3)$ as $x \ge y \ge z \ge 1$ and cyclically permute $\operatorname{tr}(ABC)$ so $C$ is the largest ($x \times y$) bank. By Theorem 1C, any spatial schedule for $\operatorname{tr}(ABC)$ with work $W$ and energy $E$ compiles to a formal spatial schedule for $AB$ (with output on the $C$-sites) with work $\le 5W$ and energy $2E$. By `spatial-rectangular-frontier` and `work-energy`:
     $$
     E = \Omega(xyz), \qquad W E = \Omega\big((xy)^2 z^{5/4}\big), \qquad T_{\mathrm{mesh}}, D_{\mathrm{wire}} = \Omega(\sqrt{xy}),
     $$
     and at energy $n^{a'+b'+c'+\kappa+o(1)}$ ($a' \ge b' \ge c' > 0, \kappa \ge 0$), work exponent satisfies $\tau \ge a' + b' + \frac{[(c' - 2\kappa)_+]^2}{4c'}$.
- **Matching upper bounds:** Compute $P = AB$ via the optimal sequential I/O, joint work-I/O, or spatial folded-array schedule for rectangular matrix multiplication, then compute $\sum_{i,j} P_{ij} C_{ji}$ in $O(N_1 N_3)$ transfers/work (or $O(xy)$ spatial energy and $O(\sqrt{xy})$ wire-depth via aligned entrywise multiplication and tree reduction). All lower bounds above are matched to arbitrary positive exponent slack (and $O(xyz)$ spatial energy with $xy z^{1/4+o(1)}$ work).

**Sharp Structural Dichotomy with No-Spill Writable Workspace:**
In `no-spill-matmul-workspace-upper/scalar-trace/README.md`, it is proved that in the *immutable-input, no-spill writable-workspace model*, $\operatorname{tr}(ABC)$ attains optimal work $n^{9/4+o(1)}$ in only $n^{16/9+o(1)}$ writable space whereas full $AB$ requires $n^{2-o(1)}$ writable space, refuting a space-preserving Baur-Strassen compiler in that model. Our Theorem 1 explains the exact boundary: in the two-level I/O model, slow memory acts as a tape decoupling epoch boundary ports ($\le 4M$) from internal epoch work ($w_j$), so Baur-Strassen succeeds completely for sequential I/O, joint work-I/O, distributed communication, and spatial 2D energy, while failing for no-spill writable workspace.

---

### 4.2 Determinant $\det(A)$

Let $A \in K^{n \times n}$ ($n \ge 3$) and $m = \lfloor n/3 \rfloor$.

- **Lower bounds (sequential I/O, joint work-I/O, distributed) via exact generic basepoint $M_0$:**
  Choose any invertible basepoint $M_0 \in GL_n(\overline{K})$ avoiding all denominator zero loci of the rational program $\mathcal{P}$ (possible since $\det(M) \not\equiv 0$ and the product of finitely many nonzero denominators is nonzero). Write $M_0 = (M_1,\, M_2,\, M_3,\, M_4)$ in column blocks of widths $(m, m, m, n - 3m)$. For $X, Y, Z \in \overline{K}^{m \times m}$, define:
  $$
  M(x, y, z) := M_0 \begin{pmatrix} I_m & xX & 0 & 0 \\ 0 & I_m & yY & 0 \\ -zZ & 0 & I_m & 0 \\ 0 & 0 & 0 & I_{n-3m} \end{pmatrix}
  = \big(M_1 - z M_3 Z,\;\; M_2 + x M_1 X,\;\; M_3 + y M_2 Y,\;\; M_4\big). \tag{DET-emb}
  $$
  Observe three decisive properties of (DET-emb):
  1. **Generic basepoint:** $M(0,0,0) = M_0$ avoids every denominator zero locus of $\mathcal{P}$, with NO $\varepsilon$-perturbation needed for I/O or distributed bounds!
  2. **Disjoint bank supports:** The $Z$-perturbation $-z M_3 Z$ touches ONLY column block $1$, the $X$-perturbation $x M_1 X$ touches ONLY column block $2$, and the $Y$-perturbation $y M_2 Y$ touches ONLY column block $3$.
  3. **Exact determinant identity in every characteristic:** By block Gaussian elimination,
     $$
     \det M(x, y, z) = \det(M_0) \cdot \det(I_m - xyz Z X Y) \equiv \det(M_0)\big(1 - xyz \operatorname{tr}(Z X Y)\big) \pmod{(x^2, y^2, z^2)}.
     $$
     Hence $[xy]\, \nabla_Z \det(M(x, y, z))\big|_{z=0} = -\det(M_0) \cdot (XY)^T$. Since $\det(M_0) \ne 0$, scaling the outer linear maps $W_\nu$ by $-\det(M_0)^{-1}$ yields an exact tensor cover of $\langle m, m, m \rangle$ over $\overline{K}$.

  Every entry of $A$ has a nonzero formal cofactor, so compulsory reads give $Q \ge n^2$. By Theorem 1, Theorem 1B, (M-seq), and (M-dist-sq):
  - **Sequential I/O:** $Q(\det(A)) = \Omega\!\left(n^2 + \frac{n^{9/4}}{M^{1/8}}\right)$ for all $n \ge 3$ and $M \ge 1$.
  - **Joint work-I/O:** $\gamma \ge \max(2, 9/4 - \mu/8)$ and $\tau \ge 9/4$.
  - **Distributed:** $\max_{1 \le i \le P} (R_i + S_i) \ge \frac{\lfloor n/3 \rfloor^2}{P^{8/9}} - \frac{B}{3}$ (for total initial ownership $\le B$ per processor).

- **Spatial 2D energy lower bound ($E = \Omega(n^3)$) via $M_0 = I_n + \varepsilon G$:**
  In the spatial model, multiplying by a dense $M_0$ would mix input rows across grid sites. Instead, pass to $L = K(G)(\varepsilon)$ and set $M_0 = I_n + \varepsilon G \in GL_n(L)$ (which avoids all nonzero denominators of $\mathcal{P}$ since $q(I_n + \varepsilon G) \not\equiv 0$ whenever $q \not\equiv 0$). Fix all entries outside blocks $(1,2)$ and $(2,3)$ to $(M_0)_{ab} \in L$, leaving $X$ directly in block $(1,2)$ and $Y$ directly in block $(2,3)$ at their exact original sites! By Theorem 1C, spatial reverse-adjoint produces $F(X, Y) = \nabla_Z \det\!\left(M_0 + \begin{pmatrix}0&X&0&0\\0&0&Y&0\\Z&0&0&0\\0&0&0&0\end{pmatrix}\right)\Big|_{Z=0}$ on the exact sites of block $(3,1)$, with work $\le 5W$ and energy $2E$. Since $\det(I_n + \varepsilon G) = 1 + O(\varepsilon)$ is a unit at $\varepsilon = 0$, $F(X, Y)$ is regular at $\varepsilon = 0$ and satisfies $F(X, Y)|_{\varepsilon=0} = (XY)^T$. Every Jacobian minor of $XY$ that is nonzero over $K(X, Y)$ is therefore nonzero for $F(X, Y)$ over $L(X, Y)$. Applying the randomly-shifted-box proof of `spatial-rectangular-frontier` Section 1 yields:
  $$
  E(\det(A)) = \Omega(n^3), \qquad T_{\mathrm{mesh}}, D_{\mathrm{wire}} = \Omega(n).
  $$
  (Moreover, $W = \Omega(n^{9/4})$ and $E = \Omega(n^3)$ immediately give $WE = \Omega(n^{21/4})$.)

- **Upper bounds for $\det(A)$ (careful separation of formal vs. arbitrary singular inputs):**
  1. **Formal rational straight-line schedule (exact model of the lower bound):** Pad $A$ with an identity block to the next power of $2$, $N < 2n$. Write $A = \begin{pmatrix} A_{11} & A_{12} \\ A_{21} & A_{22} \end{pmatrix}$. Every leading principal minor of a formal matrix $A$ is a nonzero polynomial in $K[A]$. Compute $(A^{-1}, \det(A))$ simultaneously via Strassen's block-recursive Schur complement:
     - $R_1 = A_{11}^{-1}$ and $d_1 = \det(A_{11})$ (1 recursive call of size $N/2$);
     - $R_2 = A_{21} R_1$, $R_3 = R_1 A_{12}$, $S = A_{22} - A_{21} R_3$ (3 MMs of size $N/2$);
     - $R_4 = S^{-1}$ and $d_2 = \det(S)$ (1 recursive call of size $N/2$);
     - $\det(A) = d_1 \cdot d_2$, and assemble $B_{12} = -R_3 R_4$, $B_{21} = -R_4 R_2$, $B_{11} = R_1 - R_3 B_{21}$, $B_{22} = R_4$ (3 MMs of size $N/2$).
     Base case: when $N \le c\sqrt{M}$ (all $O(1)$ subblocks fit in fast memory $M$), execute entirely in fast memory in $O(N^2)$ transfers and $O_\varepsilon(N^{9/4+\varepsilon})$ work.
     With $Q_{\mathrm{MM}}(s, M) = O_\varepsilon(s^2 + s^{9/4+\varepsilon}/M^{1/8+\varepsilon/2})$, the I/O recurrence for $N > c\sqrt{M}$ is:
     $$
     Q_{\mathrm{inv},\det}(N, M) \le 2\, Q_{\mathrm{inv},\det}(N/2, M) + 6\, Q_{\mathrm{MM}}(N/2, M) + O(N^2).
     $$
     Both terms contract geometrically: $2(N/2)^2 = \frac{1}{2} N^2$ and $2(N/2)^{9/4+\varepsilon} = 2^{-(5/4+\varepsilon)} N^{9/4+\varepsilon}$. The $\Theta(N/\sqrt{M})$ base-case leaves contribute $(N/\sqrt{M}) \cdot O(M) = O(N\sqrt{M}) = O(N^2)$ transfers and $(N/\sqrt{M}) \cdot O_\varepsilon(M^{9/8+\varepsilon/2}) = O_\varepsilon(N M^{5/8+\varepsilon/2}) = O_\varepsilon(N^{9/4+\varepsilon})$ work. Hence this **fixed straight-line rational program** simultaneously achieves:
     $$
     Q(\det(A)) = O_\varepsilon\!\left(n^2 + \frac{n^{9/4+\varepsilon}}{M^{1/8+\varepsilon/2}}\right), \qquad W(\det(A)) = O_\varepsilon\!\left(n^{9/4+\varepsilon}\right).
     $$
     *Honest scope caveat:* As a division-using straight-line program without branching, it fails pointwise on the hypersurface where any leading principal minor vanishes (including singular matrices and permutation matrices with $A_{11} = 0$).
  2. **Arbitrary (possibly singular / zero-minor) matrices with data-dependent pivoting (LUP/LSP):** Allowing zero-tests and row/column swaps, the rank-revealing rectangular recursion of Ibarra-Moran-Hui (1982) / Bunch-Hopcroft (1974) / Jeannerod-Pernet-Storjohann (2013) factors any $m \times n$ matrix ($m \le n$) over any field $K$ by splitting $A = \binom{A_1}{A_2}$ into two $(m/2) \times n$ halves, recursing on $A_1$, permuting columns of $A_2$ (which costs $O(mn)$ scalar word transfers in the scalar word-I/O model), performing one triangular inversion and one rectangular MM of shape $(m/2, r_1, n - r_1)$ (tiled into $\lceil n/m \rceil$ square $m \times m$ blocks, costing $O_\varepsilon(mn + n m^{5/4+\varepsilon}/M^{1/8+\varepsilon/2})$), and recursing on the $(m/2) \times (n - r_1)$ Schur complement. For $M < c' n^2$ this yields $Q = O_\varepsilon(n^2 \log(n/\sqrt{M}) + n^{9/4+\varepsilon}/M^{1/8+\varepsilon/2})$ (for $M = \Omega(n^2)$ everything fits in fast memory in $O(n^2)$ transfers), matching the exact exponent $\mathcal{Q} = \max(2, 9/4 - \mu/8)$ and work $O_\varepsilon(n^{9/4+\varepsilon})$ for **every** $A \in K^{n \times n}$ over **every** field $K$.
  3. **Division-free straight-line programs:** Removing all divisions AND all branches (to evaluate pointwise on singular matrices by a single division-free circuit) is not known to achieve exponent $\omega$; Kaltofen-Villard (2005) give subcubic division-free exponents strictly above $\omega$. Thus achieving $n^{9/4+\varepsilon}/M^{1/8+\varepsilon/2}$ requires either generic divisions (formal rational model) or pivoting (branching model).

---

### 4.3 Matrix Inversion $A^{-1}$

- **Lower bounds (direct mixed $xy$-jets, no Baur-Strassen needed):**
  At any invertible basepoint $M_0 \in GL_n(\overline{K})$ avoiding all denominators of $\mathcal{P}$, set $m = \lfloor n/3 \rfloor$ and
  $$
  M(x, y) = M_0 \begin{pmatrix} I_m & -xX & 0 & 0 \\ 0 & I_m & -yY & 0 \\ 0 & 0 & I_m & 0 \\ 0 & 0 & 0 & I_{n-3m} \end{pmatrix}.
  $$
  Then $M(x, y)^{-1} = \begin{pmatrix} I_m & xX & xy XY & 0 \\ 0 & I_m & yY & 0 \\ 0 & 0 & I_m & 0 \\ 0 & 0 & 0 & I_{n-3m} \end{pmatrix} M_0^{-1}$, so the $(1, 3)$ block of $[xy](M(x, y)^{-1}) \cdot M_0$ is identically $XY$. Moreover, the $X$- and $Y$-perturbations have disjoint column-block supports (column blocks $2$ and $3$). Hence:
  - Sequential I/O: $Q(A^{-1}) = \Omega(n^2 + n^{9/4}/M^{1/8})$; joint work-I/O: $\gamma \ge \max(2, 9/4-\mu/8), \tau \ge 9/4$.
  - Distributed: $\max_i (R_i + S_i) \ge \lfloor n/3 \rfloor^2/P^{8/9} - B$ (in fact using `dense-matmul-communication` directly without reverse pass, $d_{i1} = I_i^X + R_i, d_{i2} = I_i^Y + R_i, d_{i3} = O_i + S_i$).
  - Spatial 2D energy: via $M_0 = I_n + \varepsilon G$ over $K(G)(\varepsilon)$, $E(A^{-1}) = \Omega(n^3)$ and $T_{\mathrm{mesh}}, D_{\mathrm{wire}} = \Omega(n)$.
- **Matching upper bound:** Strassen's Schur-complement recursion in Section 4.2 gives $Q(A^{-1}) = O_\varepsilon(n^2 + n^{9/4+\varepsilon}/M^{1/8+\varepsilon/2})$ and $W(A^{-1}) = O_\varepsilon(n^{9/4+\varepsilon})$ (formal straight-line rational program; and for all $A \in GL_n(K)$ via branching LUP/LSP).

---

### 4.4 LU Factorization ($L, U$, Each Factor Alone, and Pivot Diagonal $\operatorname{diag}(U)$)

For a generic matrix $A \in K^{n \times n}$, let $A = LU$ be its unique formal factorization with unit lower-triangular $L$ and upper-triangular $U$.

- **Lower bounds (four progressively weaker outputs all have the exact same lower bound!):**
  Choose any generic basepoint $A_0 = L_0 U_0 \in GL_n(\overline{K})$ with nonzero leading principal minors avoiding all denominators of $\mathcal{P}$. Let $m = \lfloor n/3 \rfloor$.
  1. **Computing $U$ alone (even without $L$):** Set
     $$
     A(x, y) = L_0 \begin{pmatrix} I_m & 0 & xX & 0 \\ yY & I_m & 0 & 0 \\ 0 & 0 & I_m & 0 \\ 0 & 0 & 0 & I_{n-3m} \end{pmatrix} U_0
     = \underbrace{L_0 \begin{pmatrix} I_m & 0 & 0 & 0 \\ yY & I_m & 0 & 0 \\ 0 & 0 & I_m & 0 \\ 0 & 0 & 0 & I_{n-3m} \end{pmatrix}}_{L(x,y)} \underbrace{\begin{pmatrix} I_m & 0 & xX & 0 \\ 0 & I_m & -xy YX & 0 \\ 0 & 0 & I_m & 0 \\ 0 & 0 & 0 & I_{n-3m} \end{pmatrix} U_0}_{U(x,y)}.
     $$
     Since the product of unit lower-triangular matrices is unit lower-triangular and the product of upper-triangular matrices is upper-triangular, uniqueness of LU implies $[xy](U(x, y) U_0^{-1})_{(2,3)} = -YX$ identically (exact, no $\varepsilon$ needed!).
  2. **Computing $L$ alone (even without $U$):** Set
     $$
     A(x, y) = L_0 \begin{pmatrix} I_m & xX & 0 & 0 \\ 0 & I_m & 0 & 0 \\ yY & 0 & I_m & 0 \\ 0 & 0 & 0 & I_{n-3m} \end{pmatrix} U_0
     = \underbrace{L_0 \begin{pmatrix} I_m & 0 & 0 & 0 \\ 0 & I_m & 0 & 0 \\ yY & -xy YX & I_m & 0 \\ 0 & 0 & 0 & I_{n-3m} \end{pmatrix}}_{L(x,y)} \underbrace{\begin{pmatrix} I_m & xX & 0 & 0 \\ 0 & I_m & 0 & 0 \\ 0 & 0 & I_m & 0 \\ 0 & 0 & 0 & I_{n-3m} \end{pmatrix} U_0}_{U(x,y)}.
     $$
     Uniqueness gives $[xy](L_0^{-1} L(x, y))_{(3,2)} = -YX$ identically!
  3. **Computing ONLY the $n$ pivots $\operatorname{diag}(U)$:** Appending $n-1$ multiplications to form $\det(A) = \prod_{i=1}^n U_{ii}$ adds only $O(n)$ transfers and $O(n)$ gates, so Theorem 1 on $\det(A)$ forces $Q = \Omega(n^2 + n^{9/4}/M^{1/8})$ even for $\operatorname{diag}(U)$ alone!
  4. **Extension to algebraic computation trees (branching LUP) over infinite fields:** Over an infinite field $K$, a finite algebraic computation tree with zero-tests and data-dependent pivoting partitions $K^{n \times n}$ into finitely many constructible sets. By irreducibility of $K^{n \times n}$ in the Zariski topology, a unique leaf covers a nonempty Zariski-open subset of $K^{n \times n}$; along this generic branch the permutation $P$ and schedule are fixed, so our lower bound applies verbatim to the generic (and worst-case) I/O and work of branching LUP over every infinite field!

- **Matching upper bound for formal LU (zero $\log$ factor in $n^2$!):**
  First note that triangular matrix inversion $L^{-1} = \begin{pmatrix} L_{11}^{-1} & 0 \\ -L_{22}^{-1} L_{21} L_{11}^{-1} & L_{22}^{-1} \end{pmatrix}$ satisfies $Q_{\mathrm{trinv}}(N, M) \le 2\, Q_{\mathrm{trinv}}(N/2, M) + 2\, Q_{\mathrm{MM}}(N/2, M) + O(N^2)$, solving to $O_\varepsilon(N^2 + N^{9/4+\varepsilon}/M^{1/8+\varepsilon/2})$ with NO extra $\log$ factor (avoiding the $4$-subproblem naive TRSM recurrence whose $N^2$ term would accumulate $\log(N/\sqrt{M})$). Formal block LU then runs:
  1. $A_{11} = L_{11} U_{11}$ (1 recursive LU of size $N/2$);
  2. Invert $L_{11}$ and $U_{11}$ (2 triangular inversions of size $N/2$);
  3. $U_{12} = L_{11}^{-1} A_{12}$, $L_{21} = A_{21} U_{11}^{-1}$, $S = A_{22} - L_{21} U_{12}$ (3 MMs of size $N/2$);
  4. $S = L_{22} U_{22}$ (1 recursive LU of size $N/2$).
  This yields $Q_{\mathrm{LU}}(N, M) \le 2\, Q_{\mathrm{LU}}(N/2, M) + 2\, Q_{\mathrm{trinv}}(N/2, M) + 3\, Q_{\mathrm{MM}}(N/2, M) + O(N^2) = O_\varepsilon(n^2 + n^{9/4+\varepsilon}/M^{1/8+\varepsilon/2})$ and $W_{\mathrm{LU}}(n) = O_\varepsilon(n^{9/4+\varepsilon})$.

---

### 4.5 Multiple-RHS Linear Solving $A^{-1} B$ and the Single-RHS Barrier

Let $A \in K^{n \times n}$ and $B \in K^{n \times r}$ with $r = \lceil n^k \rceil$ ($k \ge 0$), and consider computing $A^{-1} B$.

- **Exact embedding of rectangular MM of shape $(m, m, r)$ ($m = \lfloor n/2 \rfloor$):**
  Choose any generic basepoint $(A_0, B_0)$ with $A_0 \in GL_n(\overline{K})$ avoiding all denominators of $\mathcal{P}$, and write $B_0' = A_0^{-1} B_0 = (B'_{0,1}; B'_{0,2}; B'_{0,3})$ in row blocks of sizes $(m, m, n-2m)$. Substitute:
  $$
  A(x) = A_0 \begin{pmatrix} I_m & -xX & 0 \\ 0 & I_m & 0 \\ 0 & 0 & I_{n-2m} \end{pmatrix}, \qquad B(y) = A_0 \begin{pmatrix} B'_{0,1} \\ B'_{0,2} + yY \\ B'_{0,3} \end{pmatrix}.
  $$
  Then $A(0) = A_0$, $B(0) = B_0$, and
  $$
  A(x)^{-1} B(y) = \begin{pmatrix} B'_{0,1} + x X B'_{0,2} + xy X Y \\ B'_{0,2} + yY \\ B'_{0,3} \end{pmatrix},
  $$
  so the top $m \times r$ block of $[xy](A(x)^{-1} B(y))$ is **identically $XY$** (shape $(m, m, r) = \Theta(n, n, n^k)$)!

- **Three regimes across $k \ge 0$:**
  1. **Many RHSs ($k \ge 1$): EXACT MATCH:**
     - *Lower bound:* Sequential I/O exponent $\ge \mathcal{Q}(1, 1, k; \mu)$; joint work-I/O must satisfy (J) for $(1, 1, k; \mu)$; distributed lower bound (M-dist) for $(1, 1, k)$; spatial 2D energy (via $A_0 = I_n + \varepsilon G$, $B_0 = \varepsilon H$ over $K(G, H)(\varepsilon)$ and lower semicontinuity of border rank on $V_Q \cap \mathcal{O}^{rt}$) satisfies $E = \Omega(n^{2+k})$ and $W E = \Omega(n^{2k + 13/4})$, forcing work exponent $\ge k + 5/4 > \omega(1, 1, k)$ at optimal energy $E = \Theta(n^{2+k})$ for every $k > 1$!
     - *Matching upper bound:* Compute $A^{-1}$ (cost: sequential $\mathcal{Q}(1,1,1;\mu)$ and work $9/4$ simultaneously; spatial $E = O(n^3)$, $W = n^{9/4+o(1)}$), then multiply $A^{-1} \cdot B$ using the optimal $(1, 1, k)$ schedule. Since $k \ge 1$, every feasible point $(\gamma, \tau)$ of $(1, 1, k)$ has $\gamma \ge \mathcal{Q}(1,1,k;\mu) \ge \mathcal{Q}(1,1,1;\mu)$ and $\tau \ge \omega(1,1,k) \ge 9/4$, so Step 1 is completely absorbed. Hence **for all $k \ge 1$, $A^{-1} B$ has the exact same sequential I/O exponent, joint work-I/O Pareto frontier, and energy-optimal spatial work exponent as rectangular matrix multiplication $(1, 1, k)$!**
  2. **Intermediate RHSs ($1/2 < k < 1$): STRICTLY SUPER-QUADRATIC LOWER BOUND:**
     For $1/2 < k < 1$, the residual shape $(1 - \mu/2, 1 - \mu/2, k - \mu/2)$ is strictly non-flattening whenever $\mu < 4k - 2$, giving the strictly super-quadratic I/O lower bound
     $$
     \mathcal{Q}_{A^{-1}B}(k; \mu) \;\ge\; \mathcal{Q}(1, 1, k; \mu) =
     \begin{cases}
     \mu + \dfrac{(1 + 2k - \frac{3}{2}\mu)^2}{4(k - \mu/2)}, & 0 \le \mu < 4k - 2,\\
     2, & \mu \ge 4k - 2.
     \end{cases}
     $$
     The upper bound from inverting $A$ is $\mathcal{Q}(1, 1, 1; \mu) = \max(2, 9/4 - \mu/8)$, leaving a clean open gap between $(1,1,k)$ and $(1,1,1)$ for $0 < k < 1$.
  3. **Few / Single RHS ($0 \le k \le 1/2$, especially $A^{-1} b$ at $k = 0$): EXPLICIT BARRIER:**
     For $0 \le k \le 1/2$, $\mathcal{Q}(1, 1, k; \mu) = 2$ identically (matched by compulsory reads of $A$). One might hope Baur-Strassen on $c^T A^{-1} b$ could lift single-RHS $A^{-1} b$ to $\Omega(n^{9/4}/M^{1/8})$. The next proposition proves that this is **impossible**.

**Proposition 4 (Single-RHS Linear Solve Mixed-Jet & Baur-Strassen Barrier).**
*Over any field $K$, for any $A_0 \in GL_n(\overline{K})$, $b_0, c \in \overline{K}^n$, and any affine perturbations $A(x,y) = A_0 + x\widetilde{X} + y\widetilde{Y}$ and $b(x,y) = b_0 + x\widetilde{u} + y\widetilde{v}$:*
1. *The mixed $xy$-jet $[xy](A(x,y)^{-1} b(x,y))$ has ordinary tensor rank at most $2n^2$.*
2. *For the scalar $g(A, b) = c^T A^{-1} b$, the mixed $xy$-jet $[xy]\nabla_A g(A(x,y), b(x,y))$ has tensor rank at most $6n^2$, and $[xy]\nabla_{A,b} g$ has tensor rank at most $8n^2$.*

**Proof.**
1. Expanding $A(x,y)^{-1} = A_0^{-1} - x A_0^{-1}\widetilde{X} A_0^{-1} - y A_0^{-1}\widetilde{Y} A_0^{-1} + xy A_0^{-1}(\widetilde{X} A_0^{-1}\widetilde{Y} + \widetilde{Y} A_0^{-1}\widetilde{X}) A_0^{-1} \pmod{(x^2, y^2)}$ gives
   $$
   [xy](A^{-1} b) = A_0^{-1}\widetilde{X} \cdot w_Y + A_0^{-1}\widetilde{Y} \cdot w_X,
   $$
   where $w_Y = A_0^{-1}\widetilde{Y} A_0^{-1} b_0 - A_0^{-1}\widetilde{v} \in \overline{K}^n$ is linear in $(Y, v)$ and $w_X = A_0^{-1}\widetilde{X} A_0^{-1} b_0 - A_0^{-1}\widetilde{u} \in \overline{K}^n$ is linear in $(X, u)$. Each term factors through a matrix-vector product $\overline{K}^{n \times n} \times \overline{K}^n \to \overline{K}^n$ of rank $\le n^2$, so the total rank is $\le 2n^2$.
2. Write $p(x,y) = A(x,y)^{-T} c$ and $q(x,y) = A(x,y)^{-1} b(x,y)$. Then $\nabla_A g = -p q^T$ and $\nabla_b g = p$. Thus
   $$
   [xy](\nabla_A g) = -p_{xy} q_0^T - p_x q_y^T - p_y q_x^T - p_0 q_{xy}^T.
   $$
   By part 1, $R(p_{xy}) \le 2n^2$ and $R(q_{xy}) \le 2n^2$, and multiplying by the constant vector $q_0^T$ or $p_0$ is a linear output map preserving rank. Each outer product $p_x q_y^T$ and $p_y q_x^T$ maps $\overline{K}^n \times \overline{K}^n \to \overline{K}^{n \times n}$ with rank $\le n^2$. Hence $R([xy]\nabla_A g) \le 2n^2 + n^2 + n^2 + 2n^2 = 6n^2$, and including $[xy]\nabla_b g = p_{xy}$ adds at most $2n^2$, giving $\le 8n^2$. $\square$

Because every spectral point satisfies $\phi_r(T) \le R(T)$, neither direct mixed $xy$-jets nor Theorem 1 applied to $c^T A^{-1} b$ can yield an arithmetic lower bound above $O(n^2)$ or an I/O lower bound exceeding compulsory reads $\Omega(n^2)$. This matches the longstanding open status of single-RHS dense linear solving ($\Omega(n^2)$ vs. $O(n^\omega)$).

---

### 4.6 Characteristic Polynomial $\chi_A(\lambda)$ and the Single Coefficient $c_{n-3}(A)$

Write $\chi_A(\lambda) = \det(\lambda I - A) = \lambda^n + c_{n-1}(A) \lambda^{n-1} + \dots + c_0(A)$.

- **Lower bounds (for $\chi_A(\lambda)$ AND even for the single scalar coefficient $c_{n-3}(A)$ alone!):**
  1. Since $c_0(A) = (-1)^n \det(A)$, computing $\chi_A(\lambda)$ immediately inherits every lower bound of $\det(A)$ from Section 4.2.
  2. Even more sharply, consider the **single scalar degree-3 coefficient** $c_{n-3}(A) = -\sum_{1 \le i < j < k \le n} \det(A[\{i,j,k\}])$ (the negative third elementary symmetric polynomial of the eigenvalues, well-defined over $\mathbb{Z}$ with NO division by $3$ or $6$!).
     For any $A_0 \in \overline{K}^{n \times n}$ avoiding all denominators of $\mathcal{P}$, let $m = \lfloor n/3 \rfloor$ and set $\widetilde{X} = E_1 X E_2^T$, $\widetilde{Y} = E_2 Y E_3^T$, $\widetilde{Z} = E_3 Z E_1^T$ (literal disjoint blocks of $A$, with NO mixing by $A_0$!).
     Because $c_{n-3}(A)$ is **homogeneous of degree $3$**, the coefficient of $xyz$ in $c_{n-3}(A_0 + x\widetilde{X} + y\widetilde{Y} + z\widetilde{Z})$ is **completely independent of $A_0$**, and equals the coefficient of $xyz$ in $c_{n-3}(x\widetilde{X} + y\widetilde{Y} + z\widetilde{Z})$! Since
     $$
     \det\begin{pmatrix} \lambda I_m & -xX & 0 & 0 \\ 0 & \lambda I_m & -yY & 0 \\ -zZ & 0 & \lambda I_m & 0 \\ 0 & 0 & 0 & \lambda I_{n-3m} \end{pmatrix} = \lambda^n \det(I_m - \lambda^{-3} xyz ZXY) \equiv \lambda^n - xyz \operatorname{tr}(ZXY) \lambda^{n-3} \pmod{(x^2,y^2,z^2)},
     $$
     we obtain $[xy]\, \nabla_Z c_{n-3}(A_0 + x\widetilde{X} + y\widetilde{Y} + z\widetilde{Z})\big|_{z=0} = -(XY)^T$ **over EVERY field $K$ (including $\operatorname{char} K = 2$ and $\operatorname{char} K = 3$!), at EVERY basepoint $A_0$, with ZERO $\varepsilon$-perturbation even in the spatial 2D model!**
     Wait: check compulsory reads for $c_{n-3}(A)$: every entry $A_{ij}$ participates in $\Omega(n)$ principal $3 \times 3$ minors of $A$, so $\partial c_{n-3}/\partial A_{ij} \not\equiv 0$ for all $i, j$ (when $n \ge 3$), forcing $Q \ge n^2$!
     Therefore, **even computing the single scalar $c_{n-3}(A)$ alone** obeys:
     - $Q = \Omega(n^2 + n^{9/4}/M^{1/8})$, exact joint work-I/O square frontier,
     - Distributed $\max_i (R_i + S_i) \ge \lfloor n/3 \rfloor^2 / P^{8/9} - B/3$,
     - Spatial 2D energy $E = \Omega(n^3)$ (direct from Theorem 1C without any $\varepsilon$-degeneration!).

- **Matching upper bound for formal $\chi_A(\lambda)$ (over every field $K$):**
  For a formal matrix $A \in K(A)^{n \times n}$, the Krylov matrix $K(A, e_1) = [e_1, A e_1, \dots, A^{n-1} e_1]$ is formally nonsingular over **every** field $K$ (proof: specializing $A$ to the shift matrix $S e_i = e_{i+1}$ for $i < n$, $S e_n = 0$ gives $K(S, e_1) = I_n$ with $\det = 1 \ne 0$ in every characteristic). Compute $\chi_A(\lambda)$ by the fixed straight-line rational program:
  1. If $M \ge c_0 n^2$ ($\mu \ge 2$), read $A$ once into fast memory, execute all steps in fast memory, and write the $n$ coefficients: $Q = O(n^2)$, $W = O_\varepsilon(n^{9/4+\varepsilon})$.
  2. Otherwise ($0 \le \mu < 2$): compute $K(A, e_1)$ and $w = A^n e_1$ by $\lceil \log_2 n \rceil$ doubling steps $B_{j+1} = [B_j, P_j B_j]$ (rectangular MM of size $(n, n, 2^j)$) and $P_{j+1} = P_j^2$ (square MM of size $n \times n$), costing $O(\log n) \cdot Q_{\mathrm{MM}}(n, M) = O_\varepsilon(n^{9/4 - \mu/8 + \varepsilon})$ transfers and $O_\varepsilon(n^{9/4+\varepsilon})$ work (since $9/4 - \mu/8 > 2$ absorbs $\log n$ into $\varepsilon$). Finally solve $K(A, e_1) c = -w$ via Strassen's Schur-complement inversion $K(A, e_1)^{-1}$ (Section 4.2) and one matrix-vector product, returning $\chi_A(\lambda) = \lambda^n + \sum_{k=0}^{n-1} c_k \lambda^k$.
  - *Honest scope caveat:* This fixed straight-line program requires $K(A, e_1)$ to be nonsingular (generic / cyclic $A$). For arbitrary derogatory matrices over an arbitrary field $K$, Las Vegas / deterministic Frobenius normal form algorithms (e.g., Keller-Gehrig 1985; Pernet-Storjohann 2007) use data-dependent branching to achieve $O_\varepsilon(n^{9/4+\varepsilon})$ work.

---

### 4.7 Matrix Powering $A^k$, Power Traces $\operatorname{tr}(A^k)$ (Frobenius Dichotomy!), and Iterated Multiplication $A_1 \cdots A_k$

1. **Matrix Powering $A^k$ for EVERY fixed integer $k \ge 2$ and EVERY field $K$:**
   Let $m = \lfloor n/3 \rfloor$ and define the rank-$m$ idempotent $A_0^* = \operatorname{diag}(I_m, 0_m, 0_m, 0_{n-3m})$ together with disjoint perturbations $\widetilde{X} = E_1 X E_2^T$, $\widetilde{Y} = E_2 Y E_3^T$. Direct block multiplication shows that $M(x, y) = A_0^* + x\widetilde{X} + y\widetilde{Y}$ satisfies
   $$
   M(x, y)^2 = \begin{pmatrix} I_m & xX & xy XY & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \qquad M(x, y)^k = M(x, y)^2 \quad \text{for ALL } k \ge 2! \tag{POW}
   $$
   Notice there is **no binomial coefficient $\binom{k}{2}$** in (POW), and the block size is $m = \lfloor n/3 \rfloor$ independent of $k$!
   - For $k = 2$: $A^2$ is homogeneous of degree $2$, so $[xy](A_0 + x\widetilde{X} + y\widetilde{Y})^2 = \widetilde{X}\widetilde{Y} + \widetilde{Y}\widetilde{X} = \widetilde{X}\widetilde{Y}$ holds directly at **every** basepoint $A_0$ avoiding denominators (no $\varepsilon$ needed!).
   - For $k \ge 3$: pass to $L = \overline{K(G)}(\varepsilon)$ and use $A_0 = A_0^* + \varepsilon G$ (which avoids all nonzero denominators of $\mathcal{P}$). The mixed $xy$-jet of $(A_0^* + \varepsilon G + x\widetilde{X} + y\widetilde{Y})^k$ has $(1, 3)$ block equal to $XY + O(\varepsilon)$. Applying **Lemma 2 ($\varepsilon$-Specialization Transfer)** yields, with zero loss, for **every** $k \ge 2$ and **every** field $K$ (including $\operatorname{char} K \mid k$ and $\operatorname{char} K = 2$):
     - Exact sequential I/O: $\Omega(n^2 + n^{9/4}/M^{1/8})$ matched by binary exponentiation ($\le 2\log_2 k$ square MMs) in $O_{\varepsilon, k}(n^2 + n^{9/4+\varepsilon}/M^{1/8+\varepsilon/2})$ and $W = O_{\varepsilon, k}(n^{9/4+\varepsilon})$;
     - Distributed: $\max_i (R_i + S_i) \ge \lfloor n/3 \rfloor^2 / P^{8/9} - B$;
     - Spatial 2D energy: $E(A^k) = \Omega(n^3)$ (via $A_0^* + \varepsilon G$).

2. **Scalar Power Trace $\operatorname{tr}(A^k)$ ($k \ge 3$): EXACT FROBENIUS CHARACTERISTIC DICHOTOMY:**
   With the same idempotent $A_0^* = \operatorname{diag}(I_m, 0_m, 0_m, 0_{n-3m})$ and $\widetilde{X} = E_1 X E_2^T$, $\widetilde{Y} = E_2 Y E_3^T$, $\widetilde{Z} = E_3 Z E_1^T$, direct induction on $k \ge 3$ gives:
   $$
   \operatorname{tr}\!\big((A_0^* + x\widetilde{X} + y\widetilde{Y} + z\widetilde{Z})^k\big) \equiv m + k \cdot xyz \operatorname{tr}(XYZ) \pmod{(x^2, y^2, z^2)}.
   $$
   (Indeed, every length-$k$ closed walk on the directed graph $\{1 \to 1, 1 \to 2 \to 3 \to 1\}$ using each of the three edges $1 \to 2$, $2 \to 3$, $3 \to 1$ once traverses the cycle $1 \to 2 \to 3 \to 1$ and $k - 3$ self-loops at vertex $1$; there are $k$ cyclic starting positions of this walk, yielding factor $k$!)
   This reveals a **sharp characteristic dichotomy**:
   - **Hard regime ($\operatorname{char} K \nmid k$, $k \ge 3$):** $k \ne 0$ in $K$, so dividing by $k$ and applying Theorem 1 + Lemma 2 (at $A_0 = A_0^* + \varepsilon G$) proves exact sequential I/O $\Theta_{\varepsilon, k}(n^2 + n^{9/4}/M^{1/8})$, distributed $\max_i (R_i + S_i) \ge \lfloor n/3 \rfloor^2 / P^{8/9} - B/3$, and spatial energy $E = \Omega(n^3)$!
   - **Easy Frobenius regime ($\operatorname{char} K = p > 0$ and $p \mid k$):** Write $k = p^r s$ with $p \nmid s$. By the Frobenius identity over $\mathbb{F}_p$-algebras, every non-constant cyclic orbit of length $p$ cancels modulo $p$, so $\operatorname{tr}(A^{p^r s}) = \big(\operatorname{tr}(A^s)\big)^{p^r}$ identically in $K[A]$!
     - If $s = 1$ (e.g., $\operatorname{tr}(A^3)$ over $\mathbb{F}_3$ or $\operatorname{tr}(A^4)$ over $\mathbb{F}_2$): $\operatorname{tr}(A^{p^r}) = (\sum_{i=1}^n A_{ii})^{p^r}$ takes only **$O(n)$ I/O and $O(n + r \log p)$ arithmetic gates**!
     - If $s = 2$ (e.g., $\operatorname{tr}(A^6)$ over $\mathbb{F}_3$): $\operatorname{tr}(A^{2p^r}) = (\sum_{i,j} A_{ij} A_{ji})^{p^r}$ takes only **$O(n^2)$ I/O and $O(n^2 + r \log p)$ arithmetic gates**!
     - If $s \ge 3$ and $r \ge 1$: $\operatorname{tr}(A^{p^r s}) = (\operatorname{tr}(A^s))^{p^r}$ has identically **zero** formal gradient $\nabla_A \operatorname{tr}(A^{p^r s}) \equiv 0$, so first-order Baur-Strassen gives zero (an honest characteristic-$p$ boundary of differential methods!).

3. **Iterated Matrix Multiplication $A_1 A_2 \cdots A_k$ and Cyclic Trace $\operatorname{tr}(A_1 \cdots A_k)$:**
   For any fixed $k \ge 2$ and rectangular chain dimensions $A_t \in K^{n_{t-1} \times n_t}$ ($n_t = \lceil n^{a_t} \rceil$), choosing generic basepoints $A_1^{(0)}, \dots, A_k^{(0)}$ avoiding all denominators and perturbing $A_i = A_i^{(0)} + xX$, $A_j = A_j^{(0)} + yY$ ($1 \le i < j \le k$) produces $[xy](A_1 \cdots A_k) = P_1 X P_2 Y P_3$ where $\operatorname{rank}(P_1) = \min_{0 \le t < i} n_t$, $\operatorname{rank}(P_2) = \min_{i \le t < j} n_t$, and $\operatorname{rank}(P_3) = \min_{j \le t \le k} n_t$. Thus $A_1 \cdots A_k$ inherits the exact sequential I/O, joint work-I/O, distributed, and spatial lower bounds of **every** embedded rectangular triple
   $$
   \big(\min_{0 \le t < i} a_t,\;\; \min_{i \le t < j} a_t,\;\; \min_{j \le t \le k} a_t\big) \qquad (1 \le i < j \le k).
   $$
   For square $n \times n$ matrices ($a_t = 1$), this yields exact sequential I/O $\Theta_{\varepsilon,k}(n^2 + n^{9/4}/M^{1/8})$, exact joint square frontier, distributed $\Omega(n^2/P^{8/9}) - B$, and spatial energy $E = \Omega(n^3)$.
   For the scalar cyclic chain trace $\operatorname{tr}(A_1 \cdots A_k)$ ($k \ge 3$), Theorem 1 differentiating with respect to $A_k$ recovers $(A_1 \cdots A_{k-1})^T$ identically over **every** field $K$ (no Frobenius collapse since the $k$ matrices are distinct!), yielding the exact same bounds as $A_1 \cdots A_{k-1}$.

---

## 5. Summary Table of Main Results

| Problem | Sequential Word-I/O Exponent ($\mu = \log_n M$) | Joint Work-I/O Frontier | Distributed Lower ($P$ procs, ownership $\le B$) | Spatial 2D Energy ($E$, $WE$) | Key Technique & Exact Caveats |
|---|---|---|---|---|---|
| **Rectangular $\operatorname{tr}(ABC)$** $(a,b,c)$ | **Exact** $\mathcal{Q}(a,b,c;\mu)$ | **Exact** match to (J) | $\sum_i \prod_j (I_i^{(j)} + T_i)^{r_j/D(r)} \ge \prod_j S_j^{r_j/D(r)}$ | $E=\Omega(xyz)$, $WE=\Omega((xy)^2 z^{5/4})$ | Thms 1, 1B, 1C. All fields. Contrasts with no-spill workspace! |
| **Determinant $\det(A)$** ($n \times n$) | **Exact** $\max(2,\, 9/4 - \mu/8)$; finite $\Omega(n^2 + n^{9/4}/M^{1/8})$ | **Exact** square frontier ($\gamma \ge \max(2, 9/4-\mu/8), \tau \ge 9/4$) | $\max_i T_i \ge \lfloor n/3 \rfloor^2/P^{8/9} - B/3$ | $E = \Omega(n^3)$, $T_{\mathrm{mesh}}, D_{\mathrm{wire}} = \Omega(n)$ | Thm 1 + generic $M_0$ (no $\varepsilon$ for I/O/dist; $I+\varepsilon G$ for spatial). Upper: formal Schur SLP; arbitrary $A$ via branching LUP. |
| **Inversion $A^{-1}$** ($n \times n$) | **Exact** $\max(2,\, 9/4 - \mu/8)$ | **Exact** square frontier | $\max_i T_i \ge \lfloor n/3 \rfloor^2/P^{8/9} - B$ | $E = \Omega(n^3)$ | Direct $xy$-jet at generic $M_0$. Upper: Strassen Schur complement. |
| **LU / $L$ alone / $U$ alone / $\operatorname{diag}(U)$** | **Exact** $\max(2,\, 9/4 - \mu/8)$ | **Exact** square frontier | $\Omega(n^2/P^{8/9}) - B$ | $E = \Omega(n^3)$ | Direct $xy$-jet for $L$ or $U$; Thm 1 for $\operatorname{diag}(U)$. Upper: trinv-based formal LU (no $\log$ in $n^2$). Extends to branching LUP over infinite fields. |
| **Multi-RHS $A^{-1} B$** ($B \in K^{n \times n^k}$) | **$k \ge 1$: Exact** $\mathcal{Q}(1,1,k;\mu)$. **$1/2 < k < 1$:** Lower $\mathcal{Q}(1,1,k;\mu) > 2$ ($\mu < 4k-2$). **$k = 0$:** $\Omega(n^2)$ + Barrier. | **$k \ge 1$: Exact** match to (J) for $(1,1,k)$ | Rectangular (M-dist) for $(1,1,k)$ | **$k \ge 1$:** $E=\Omega(n^{2+k})$, $WE=\Omega(n^{2k+13/4})$ | Direct $xy$-jet at generic $(A_0, B_0)$. Prop. 4 proves rank $\le 8n^2$ barrier for single-RHS $A^{-1}b$ & Baur-Strassen. |
| **Char. Poly $\chi_A(\lambda)$ & single $c_{n-3}(A)$** | **Exact** $\max(2,\, 9/4 - \mu/8)$ | **Exact** square frontier | $\max_i T_i \ge \lfloor n/3 \rfloor^2/P^{8/9} - B/3$ | $E = \Omega(n^3)$ (exact for $c_{n-3}$, no $\varepsilon$) | Thm 1 on $c_{n-3}(A)$ (degree 3, all chars incl. 2 & 3!). Upper for formal $\chi_A$: Krylov squaring + Schur inversion. |
| **Powering $A^k$ ($k \ge 2$) & $\operatorname{tr}(A^k)$ ($k \ge 3$)** | **$A^k$:** Exact $\max(2, 9/4-\mu/8)$ all chars! **$\operatorname{tr}(A^k)$:** Exact if $\operatorname{char} K \nmid k$; **$O(n)$ if $k=p^r$**! | Exact square frontier (in hard regimes) | $\Omega(n^2/P^{8/9}) - B$ | $E = \Omega(n^3)$ | Lemma 2 on $A_0^* = \operatorname{diag}(I_m,0,0)$ ($M^k = M^2$). Sharp Frobenius dichotomy for $\operatorname{tr}(A^k)$. |

---

## 6. Prior Art Comparison

1. **Classical Baur-Strassen (1983):** Established $L(\nabla f) \le 5 L(f)$ for arithmetic circuit size, with no memory-hierarchy, communication, or spatial-energy bounds. Our Theorem 1 lifts Baur-Strassen to the **epoch level** in communication models, preserving port caps up to a factor $2$ ($2M \to 4M$), rank bounds up to a factor $3$ ($2w_j \to 6w_j$), and strict chronological triangularity without requiring the reverse pass to run in $O(M)$ fast memory.
2. **Ballard-Demmel-Holtz-Schwartz (SIMAX 2011; SPAA 2011 / JACM 2012; Berkeley TR 2012):** Established I/O lower bounds for (a) classical $O(n^3)$ LU/Cholesky/QR/eigenvalue algorithms via Loomis-Whitney inequalities on fixed 3-nested-loop CDAGs ($\Omega(n^3/\sqrt{M})$), and (b) fixed classes of Strassen-like recursive bilinear CDAGs via small-set graph expansion ($\Omega((n/\sqrt{M})^{\omega_0} M)$). Those proofs assume a prescribed CDAG (forbidding arbitrary nonlinear intermediates, divisions, and arbitrary recomputation) and do not resolve arbitrary straight-line schedules for scalar outputs like $\det(A)$ or $\operatorname{tr}(ABC)$.
3. **Solomonik-Demmel (2011) & Ju-Zhang-Solomonik (2021):** Analyze communication-optimal 2.5D schedules and rank expansion of nested bilinear algorithms without recomputation; they do not cover arbitrary rational straight-line programs or scalar outputs via epoch-level differentiation.
4. **Repository foundations (`dense-matmul-communication`, `dense-matmul-communication/joint`, `spatial-rectangular-frontier`, `work-energy`, `no-spill-matmul-workspace-upper/scalar-trace`):** Supplied the arbitrary-tape mixed-jet cover for matrix multiplication, the transport-concavity-minimax derivation, the spatial shifted-box and border-rank machinery, and the no-spill workspace separation for $\operatorname{tr}(ABC)$. Our contributions are: (i) the Epoch-Level Baur-Strassen Transfer (Theorems 1, 1B, 1C) lifting these bounds to scalar rational functions and gradients, (ii) the $\varepsilon$-Specialization Transfer Lemma (Lemma 2), (iii) exact generic-basepoint and idempotent embeddings for $\det(A)$, $A^{-1}$, $LU$ ($L, U, \operatorname{diag}(U)$), $A^{-1} B$, $\chi_A(\lambda)$ / $c_{n-3}(A)$, $A^k$, $\operatorname{tr}(A^k)$, and $A_1 \cdots A_k$, (iv) the exact Frobenius dichotomy for $\operatorname{tr}(A^k)$, and (v) the single-RHS $A^{-1} b$ mixed-jet/Baur-Strassen barrier (Proposition 4).
5. **External spectral inputs and square I/O upper bound:** OpenAI (Nov 24, 2026) and Vassilevska Williams (Nov 25, 2026) provide the contact tripod and exact arithmetic exponents. Haibin Lai (Nov 29, 2026, *Word-I/O Complexity of Recursive Realizations of the Nine-Fourths Matrix-Multiplication Bound*, Remark 4 and Corollary 5) gave the square matrix-multiplication word-I/O upper exponent pair $(9/4, 1/8)$ for recursive bilinear realizations without recomputation; it does not treat arbitrary straight-line schedules, scalar outputs ($\det(A), \operatorname{tr}(ABC), c_{n-3}(A)$), or epoch-level Baur-Strassen transfers.

---

## 7. Reproducibility

Run the standalone exact-arithmetic replay (Python 3 standard library only, zero external dependencies):

```sh
bash replay.sh
```

This checks `SHA256SUMS`, runs `python3 -B verify.py`, and confirms byte-identical reproduction of `verified.json` across `F_2`, `F_3`, `F_5`, and `Q`.
