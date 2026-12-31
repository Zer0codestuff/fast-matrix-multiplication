# Explicit binary matroids of exponential linear and semidefinite extension complexity

> **Unconditional Lean 4 formalization (31 Dec 2026):** [formalization/binary-matroid](../../formalization/binary-matroid/README.md) now discharges BOTH external hypotheses (`GarciaStichtenoth` and `PelleritiPokuttaThm31`) completely in Lean 4 (`BinaryMatroid.binary_matroid_exact` and `BinaryMatroid.binary_matroid_exponential`, 0 `sorry`, `[propext, Classical.choice, Quot.sound]` only; see [REPORT.md](../../formalization/binary-matroid/REPORT.md)).

Theorem — 2026-12-28. The construction is an ordinary binary matrix. Its key is an algebraic-curve multiplication defect made into an exact rank defect, followed by a fixed common contraction. The field below is a tool for constructing the binary representation, not the field of the polyhedral lift (which is real). No cryptographic construction, assumption, or application is involved.

## 1. Statement and direct prior gate

For every fixed $1\leq \alpha_0<2$, there is a deterministic polynomial-time constructible family of binary matroids on every sufficiently large ground size $N$ such that:

* The base and independence polytopes both have linear extension complexity and real positive-semidefinite extension complexity $\exp(\Omega_{\alpha_0}(N))$. Thus the worst binary-matroid complexity of each kind is $2^{\Theta(N)}$, since the ordinary rank inequalities give an exponential upper bound (also a diagonal PSD lift).
* Even the simultaneous linear or semidefinite formulations of maximum nonnegative-weight bases or independent sets within any factor $1\leq\alpha\leq\alpha_0$ have size $\exp(\Omega_{\alpha_0}(N))$, already for zero-one weights. The formulation must be exact at all actual solutions and certify the approximation bound for all its feasible points; this is not a hardness claim about finding a solution.
* On the same family, minimum-cost bases within every fixed finite factor $\beta\geq1$ require size $\exp(\Omega_{\alpha_0,\beta}(N))$, with zero-one costs. With strictly positive integer costs the conclusion holds for two fixed cost values depending only on the indicated factors.

The family may depend on the fixed maximum factor cutoff $\alpha_0$; no one fixed constant-field family is asserted to give a uniform exponent for cutoffs tending to two. The exact extension result alone requires no approximation parameter beyond taking $\alpha_0=1$. This is a sharp exponential dependence on actual ground size, not merely a superpolynomial or a lower bound in the length of an implicit oracle.

**Primary prior:** Aprile–Fiorini, *Regular matroids have polynomial extension complexity*, [final paper](https://www.research.unipd.it/retrieve/eadb2bc7-5bdf-4767-9390-d5308421ac69/Submitted_RegularMatroids.pdf), concluding question (binary case). Aprile, *Extended formulations for matroid polytopes through randomized protocols*, [2022 paper](https://www.research.unipd.it/retrieve/e14fb26f-ce08-3de1-e053-1705fe0ac030/EXTENDED%20FORMULATIONS%20FOR%20MATROID%20POLYTOPES.pdf), introduction, names the polynomial-versus-superpolynomial binary case. Aprile's [Dec 2026 regular-matroid improvement](https://arxiv.org/abs/2612.23855) is confined to regular matroids, a strict subclass. Pelleriti–Pokutta, [arXiv:2612.35578v1](https://arxiv.org/html/2612.35578v1), Appendix D.1–D.5, Theorems D.1–D.2, give near-exponential explicit *independence-oracle* matroids. Their Remark D.10 and Proposition D.11 explicitly distinguish their nonbinary elementary split construction from the still unresolved representable case. Their bounded-independence rank lower bound (Theorem 3.1, Corollary 3.6) is the analytic ingredient used here, not a result we claim to reprove. The new ingredient is the representation below: it realizes the required shifted distance slack with an actual binary matrix and obtains linear-in-ground-size exponent via fixed-field function spaces.

Current primary search, 2025–26, including the December record and recent matroid extension-complexity papers, found no equal-scope binary family. The theorem uses the named bounded-independence result as stated (recent preprint with Lean verification). This is not a new unconditional proof of its analytic lemma.

## 2. A rank-defect compiler over a field

Write $F=\mathbb F_q$, and let $m,d\geq1$. Let $C,D,W\subset F^m$ be linear spaces with the following properties. Products in this section are coordinatewise, denoted by $\odot$:

$$
\dim D=d,\qquad C\odot D\subset W,\qquad
s\odot D\text{ has dimension }d,\qquad (s\odot D)\cap W=\{0\}.
\tag{1}
$$

Here $s\in F^m$ is fixed. Thus there exists a linear map $H:F^m\to F^d$ annihilating $W$ and mapping $s\odot D$ bijectively to $F^d$. Construct it by adjoining the columns of $\operatorname{diag}(s)D_0$ to a basis of $W$, then extending to a basis of $F^m$; here $D_0\in F^{m\times d}$ has columns a basis of $D$. Prescribe zero on the kernel bank and unit coordinate values on the $s\odot D$ bank, then solve this finite invertible linear system. No generic projection or unverified existence of a nonsingular minor is being used.

For each position $i\in[m]$ and letter $u\in F$, introduce the ground column
$$
a_{i,u}=\begin{pmatrix}e_i\\uH e_i\end{pmatrix}\in F^{m+d}.
$$
Initially adjoin the fixed $d$ columns $f_j=(D_0 e_j,0)^\top$. The latter are independent. If $z\in F^m$, let $A_z$ denote the labelled transversal of the $m$ columns $a_{i,z_i}$, and $F_0$ the fixed bank. Elimination of the actual top identity gives
$$
\operatorname{rank}_F(A_z\cup F_0)
=m+\operatorname{rank}_F(H\operatorname{diag}(z)D_0).
\tag{2}
$$
Indeed the $m\times m$ top block is literally $I_m$; subtracting its column combination $D_0$ from the fixed bank leaves only the bottom block $-H\operatorname{diag}(z)D_0$.

For every $x\in C$, (1) makes the residual in (2) zero. For every $y\in s+C$, the residual is exactly $H\operatorname{diag}(s)D_0=I_d$ in the prescribed coordinates. The two set ranks are therefore $m$ and $m+d$, respectively. Contract the entire independent bank $F_0$, i.e. apply the explicit quotient by its span to each remaining ground column. In the resulting $m$-dimensional representation,
$$
r_F(A_x)=m-d\quad(x\in C),\qquad
r_F(A_y)=m\quad(y\in s+C).
\tag{3}
$$
The shifted transversals are **actual bases** of the whole contracted matroid, with no truncation (which would not preserve binary representability). All transversals have the same number $m$ of labels; their intersection has exactly the number of matching symbols. The common contraction is what makes the approximation threshold approach two rather than $3/2$.

## 3. Fixed-field curve spaces give a linear defect and linear uniformity

Use a square $q=R^2$, $R=2^t$ a sufficiently large **fixed** power of two. Let $h=\log_2q=2t$. We use the second Garcia–Stichtenoth tower, in the standard indexing with the first rational function field at level zero. Its explicit rational evaluation places number
$$
m=(R^2-R)R^e,\qquad g<m/(R-1),
$$
and there is a distinguished rational place $P_\infty$ outside these $m$ places. See Garcia–Stichtenoth, *On the asymptotic behaviour of some towers of function fields over finite fields*, JNT 61 (1996), and Shum–Aleshnikov–Kumar–Stichtenoth–Deolalikar, *A low-complexity algorithm for the construction of algebraic-geometric codes better than the Gilbert–Varshamov bound*, IEEE TIT 47 (2001), 2225–2241, [DOI](https://doi.org/10.1109/18.945244). A direct current statement of the tower parameters and deterministic polynomial generator computation is [arXiv:2612.17397v1 §3.1 Lemma 3.3 and proof](https://arxiv.org/html/2612.17397v1#S3.SS1); see also [Guo et al., §5.2, one-point Riemann–Roch basis algorithm](https://zeyuguo.bitbucket.io/papers/BTT.pdf). The code-product fact alone is classical; these sources do not contain the matroid compiler (2)–(3).

Choose $\delta=\min\{1/32,(2-\alpha_0)/64\}>0$, and $R$ so large that $1/(R-1)\leq\delta/4$. It is constant as $N\to\infty$. Set
$$
a=\lfloor4\delta m\rfloor,\quad
b=\lfloor(1/2-4\delta)m\rfloor,\quad c=a+b+1.
$$
At sufficiently large levels $a,b\geq2g-1$, $c\geq2g$, and $c+b<m$. For the common evaluation map at the $m$ places put
$$
C=\operatorname{ev}L(aP_\infty),\quad
D=\operatorname{ev}L(bP_\infty),\quad
W=\operatorname{ev}L((a+b)P_\infty).
$$
Here $L(D')$ denotes the space of rational functions with divisor at least $-D'$, including zero. The evaluations are injective even on $L((c+b)P_\infty)$: a nonzero function in that space cannot have at least $m>c+b$ distinct zeros. Riemann–Roch gives $d=\dim D=b-g+1$, and
$$
d/m\geq 1/2-17\delta/4. \tag{4}
$$
Products of functions add their pole bounds, proving $C\odot D\subset W$.

By the Riemann–Roch dimension jump at $c\geq2g$, find a function $\psi\in L(cP_\infty)\setminus L((c-1)P_\infty)$; it has pole order exactly $c$ at $P_\infty$ and no other pole. Put $s=\operatorname{ev}\psi$. Every nonzero $v\in L(bP_\infty)$ has nonnegative pole order at $P_\infty$: if it had a zero there and no pole anywhere it would be a globally regular constant vanishing somewhere, hence zero. Accordingly $\psi v$ has pole order at least $c>a+b$ and belongs to $L((c+b)P_\infty)$. Injectivity of evaluation shows that no nonzero such product belongs to $W$; it also shows multiplication by $s$ is injective on $D$, including if some entries of $s$ vanish. This proves all of (1). All required bases, the two spaces differing by one pole order, and all their evaluations are obtainable by the cited deterministic polynomial-time one-point tower algorithm. Ordinary elimination constructs $H$ and the quotient in polynomial time.

Finally, uniform $x\in C$ is $k$-wise uniform on its $m$ field symbols for
$$
k= a-2g+1\geq (7/2)\delta m. \tag{5}
$$
For a set $S$ of at most $k$ evaluation places, the linear restriction map from $L(aP_\infty)$ has kernel $L(aP_\infty-\sum_{P\in S}P)$. Both divisor degrees are at least $2g-1$; Riemann–Roch gives a dimension difference $|S|$. Thus the restriction is surjective, and uniform input is exactly uniform on those coordinates. Translation by $s$ preserves the same property for uniform $y\in s+C$. Any fixed bijective binary serialization of each field symbol gives $k$-wise uniformity on bits: any set of at most $k$ bits involves at most $k$ symbols, whose bits are jointly uniform. There is no assumption of independence of all $mh$ bits.

## 4. Actual binary representation and physical slack

Fix a basis $\theta_1,\ldots,\theta_h$ of $F$ over $\mathbb F_2$. Apply the field restriction to the **contracted** representation (3): replace each labelled ground column $v_{i,u}\in F^m$ by the $h$ labelled binary columns consisting of the coordinates of $\theta_l v_{i,u}$, $1\leq l\leq h$, in the $mh$-dimensional binary space underlying $F^m$. For any collection of complete labelled groups its binary span is literally the same subset of $F^m$ as the original field span, because every coefficient in $F$ expands uniquely in the basis. Its binary rank is $h$ times the field rank. The binary construction is therefore an ordinary $(mh)\times N$ matrix with
$$
N=hmq
$$
labelled columns (parallel or zero columns, if any, are permitted in matroids). The field size and $h$ are constants. Expanding after quotient is also the same as expanding first and contracting the $hd$-column binary expansion of $F_0$, but we do not need that equivalence.

Write $X_x$ for the full selected binary groups of the center $A_x$ and $B_y$ for the full groups of shifted $A_y$. Then
$$
|X_x|=|B_y|=hm,\quad r(X_x)=h(m-d),\quad B_y\text{ is a basis of rank }hm,
\quad |X_x\cap B_y|=h(m-D_H(x,y)),
\tag{6}
$$
where $D_H$ is Hamming distance in the field alphabet. Even if ground vector values coincide, their distinct labels in (6) are not identified. Each $X_x$ contains an independent set of its full rank, which extends to a binary basis. Hence the maximum intersection of any independent set or basis with $X_x$ is exactly $h(m-d)$, and the minimum outside cost of a basis is exactly $hd$.

The genuine rank-inequality slack on the actual shifted bases is
$$
r(X_x)-|B_y\cap X_x|=h(D_H(x,y)-d)\geq0.
\tag{7}
$$
This is a nonnegative submatrix of valid rank inequalities versus vertices for both polytopes. It is not a signed slack or a matrix with entries edited after the fact. For any approximation factor $1\leq\alpha\leq\alpha_0$, the maximum-weight objective $1_{X_x}$ has exact optimum $h(m-d)$, so its guarantee slack divided by $hm$ equals
$$
M_{xy}=D_H(x,y)/m-\eta,\qquad
\eta=1-\alpha(1-d/m).
\tag{8}
$$
By (4) and the choice of $\delta$,
$$
\eta\geq (2-\alpha_0)/2-(17/4)\alpha_0\delta
\geq (2-\alpha_0)/4>0.
$$
For minimum-cost bases with costs 0 on $X_x$ and 1 outside it, the guarantee slack divided by $hm$ is the same matrix with $\eta=d/(m\beta)$. For positive integer costs 1 on $X_x$ and $1+T$ outside, the optimum is $hm+Thd$; divide the minimum guarantee slack by $Thm$ to get $\eta=(d/m-(\beta-1)/T)/\beta$. Fix $T$ large enough for a positive constant lower bound on this margin. Thus every claimed objective has a fixed positive margin, nonnegative matrix entries, and known exact sound guarantee. In each case $\eta\leq1$.

## 5. Exponential lower bound and all dimensions

Apply Pelleriti–Pokutta [2612.35578v1, Theorem 3.1](https://arxiv.org/html/2612.35578v1#S3.Thmtheorem1) to the normalized genuine matrix (8). For clarity, its hypotheses are verified directly rather than invoking a sparse-paving gadget. In the bit serialization of length $mh$, each column of (8) is the restriction of the real polynomial
$$
F_y(u)=m^{-1}\sum_{i=1}^{m}[u_i\ne \operatorname{bin}(y_i)]-\eta,
$$
where the displayed indicator on the $h$-bit block is the polynomial $1-\prod_{l=1}^h(1-b_{il})$, with $b_{il}$ the bit-mismatch affine function. It has degree at most $h$. On actual row strings it lies in $[0,1]$ by feasibility. Let $j=\lfloor k/2\rfloor$, so $j=\Omega(m)\geq h$ and both lists are $2j$-wise uniform by (5). Noise of correlation $\rho^2=1-\eta/h$ at its own column string flips each bit with probability $\eta/(2h)$. The expected symbol mismatch is $1-(1-\eta/(2h))^h\leq\eta/2$; the noisy polynomial value is at most $-\eta/2$ for **each** column. Our actual fixed square field has $h\geq2$. All margins here are fixed positive constants, so Theorem 3.1 yields
$$
\min\{\operatorname{rank}_+M,(\operatorname{rank}_{\rm psd}M)^2\}
\geq \exp(\Omega(j))=\exp(\Omega(m)).
$$
In particular this is $\exp(\Omega(N))$ for **both** ranks, since $N=hmq$ and $h,q$ are fixed. The same conclusion could be obtained from their Corollary 3.6 by scaling by $1/h$ and adding the nonnegative local discrepancy between binary and symbol Hamming distance: its nonnegative rank is at most $mq$, indexing a term by a coordinate and its row symbol. The direct noisy polynomial avoids even that correction. The analytic estimate itself is credited.

Finally, the direct factorization theorem [2612.35578v1, Theorem 2.4](https://arxiv.org/html/2612.35578v1#S2.Thmtheorem4) bounds the nonnegative or PSD rank of this selected, positively scaled slack matrix by the formulation size plus one. It applies also to non-strictly-feasible PSD lifts, using their minimal cone face. This proves each lower bound in §1, including classical exact lifts of both polytopes.

The tower lengths multiply by the fixed constant $R$, hence so do the ground sizes. For any sufficiently large requested $N'$, use the largest tower ground size $N\leq N'$, and pad by $N'-N$ loops (zero representation columns). Then $N>N'/R$. Loops neither alter the feasible solutions nor affect the displayed zero-one objectives; equivalently the old polytope embeds with zeros in the new coordinates. For the positive-cost objective the loop costs may be arbitrary positive values since loops are never selected. Thus the same exponential lower bound holds in actual requested ground size on all sufficiently large dimensions. The deterministic polynomial construction writes only the binary matrix and never enumerates its exponentially many centers/bases.

**Exact reproduction.** Run the standard-library Python verifier using the accompanying replay script. The fixture checks literal finite-field generator matrices and the actual quotient, finite-field ranks before and after the contraction, binary ranks and real-labelled set intersections, actual greedy completion of row centers, uniformity of small-coordinate projections, and all approximation-slack formulas on Reed–Solomon codes and on positive-genus Hermitian curves over $\mathbb F_4$ and $\mathbb F_{16}$. It includes 203 actual code products, 2,778 projected rank tests, 80 literal uniform distributions, 322 selected physical rank tests, 36 actual greedy basis completions and 4,880 objective-slack cells. It is not a numerical verification of the asymptotic tower theorem or of the cited analytic lower bound; those ingredients are named theoretical inputs.

Independent adversarial mathematical review and independent exact replay of all fixture outputs were completed on 2026-12-28. The replay is a verification of the finite-field construction and slack identities, not a substitute for the stated asymptotic proof or cited analytic theorem.
