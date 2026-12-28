# Sharp universal asymptotic subrank from local dimensions: the complete shape frontier

## Theorem

Let $F$ be any field, let $d\ge2$ be fixed, and let a nonzero $d$-tensor $T$ have one-mode flattening ranks $n_1,\ldots,n_d$. Write $a_i=\log n_i$ (the same logarithm base is used throughout). The feasible shape inequalities are $0\le a_i\le\sum_{j\ne i}a_j$. We give the **exact worst-case asymptotic subrank exponent throughout this entire shape region**, including all rectangular three-tensors and all orders.

For each $i$ let
$$
 \mathcal S_i(a)=\{(s_{ij})_{j\ne i}:0\le s_{ij}\le a_j,\ \sum_{j\ne i}s_{ij}=a_i\}.
$$
Such a vector describes an actual star of two-party identity wires centered at $i$, with edge log dimensions $s_{ij}$. Let $\mathcal C$ be the set of unordered nontrivial bipartition cuts of the $d$ parties, and let $\Delta(\mathcal C)$ be its probability simplex. For $w\in\Delta(\mathcal C)$ set
$$
 d_w(i,j)=\sum_{C\in\mathcal C} w_C\,\mathbf1\{C\text{ separates }i,j\},\qquad
 p_i(w,a)=\min_{s_i\in\mathcal S_i(a)}\sum_{j\ne i}d_w(i,j)s_{ij}.
$$
Define the finite-dimensional, explicit shape function
$$
 L_d(a)=\min_{w\in\Delta(\mathcal C)}\max_{i\in[d]}p_i(w,a). \tag{1}
$$
Then every $T$ above has
$$\log\widetilde Q(T)\ \ge\ L_d(a). \tag{2}$$
For each feasible real shape $a$ and every growing integer $N$, there are explicit binary tensors with local ranks $\Theta_d(N^{a_i})$ whose asymptotic subrank is at most $O_d(N^{L_d(a)})$. Here and below the big-theta statements are exponent statements, with absolute dimension-independent multiplicative constants for a fixed order. The function is homogeneous and continuous, so (1) is the exact universal worst-case exponent for all orders and shapes. For infinite fields there are even tensors of the **exact prescribed integer local ranks** with $\widetilde Q\le d\,2^{d-1}\exp L_d(a)$ with natural logarithms. We use only a generic compression for this exact-format variant; the exponent witnesses are explicit binary tensors over every field.

For three tensors the variational problem has the simple closed form: sort $a\ge b\ge c\ge0$, with $a\le b+c$. Then
$$
 \boxed{L_3(a,b,c)=\frac{bc}{2b+c-a}} \tag{3}
$$
when $b>0$, with value zero in the all-zero case. In particular every concise $n\times n\times n$ tensor over every field satisfies
$$\boxed{\widetilde Q(T)\ge\sqrt n}.$$
This resolves the cube-root versus square-root gap in Briët–Christandl–Leigh–Shpilka–Zuiddam (ITCS 2024, Discrete Analysis 2025, Theorem 1.8 and discussion), where the known general lower exponent was $1/3$ and the example upper exponent was $1/2$. The full rectangular frontier (3) and its arbitrary-order version (1) are sharp. We make no claim that ordinary subrank or border subrank satisfies the same bound, nor a new tensor rank or matrix multiplication exponent.

The proof uses an actual, backwards conditional-type extraction of star tensors from arbitrary tensor flattenings. In particular the three-tensor proof does **not** rely on the recent semidirect-sum spectral inequality or any new matrix multiplication exponent. We give explicit Vandermonde maps and separate output-block inverses, followed by a min-cut schedule and a matching direct-sum construction.

## 1. A pivot degeneration with an independent edge label

First restrict each input space to its effective flattening rank, working with a concise tensor. Fix a center $i$. Regard the $i$-slices as a linearly independent collection of $n_i$ tensors in the other $d-1$ spaces. Choose their basis by row echelon elimination in lexicographic order of the opposite multi-indices. Its pivots form a collection
$$P_i\subseteq\prod_{j\ne i}[n_j],\qquad |P_i|=n_i,$$
of distinct multi-indices. The tensor is equivalent to one whose slice with pivot $p$ has coefficient one there and zero at all earlier coordinates. No assertion is made that the pivots cover every opposite coordinate.

Choose mixed-radix nonnegative integer weights $w_j(k)$ on the opposite modes so that their sum is a strictly increasing lex-coordinate weight. Scale each opposite coordinate by $t^{w_j(k)}$, and scale the center slice indexed by $p$ by $t^{-\sum_jw_j(p_j)}$. Every resulting nonzero coefficient has a nonnegative exponent; exactly the pivot positions have exponent zero. Consequently $T$ degenerates to the **literal incidence tensor**
$$
 H_{P_i}=\sum_{p\in P_i}e_p^{(i)}\otimes\bigotimes_{j\ne i} e_{p_j}^{(j)}. \tag{4}
$$
The center is an independent physical label for each complete opposite tuple. All operations here are field-independent, with no division by the characteristic; negative weights may be cleared by a common scalar power in the definition of degeneration.

This step is valid in arbitrary order. A related use of slice-space pivots is in the Briët et al. paper, Section 5; the diagonal matching extraction there does not produce the stars below.

## 2. Backward conditional-type extraction: actual star restrictions

We prove a mechanism for an arbitrary finite set $P\subseteq X_1\times\cdots\times X_\ell$, with $\ell=d-1$, in the independent-label tensor
$$H_P=\sum_{p\in P}e_p^{(0)}\otimes e_{p_1}^{(1)}\otimes\cdots\otimes e_{p_\ell}^{(\ell)}.$$
Use the uniform distribution on $P$, and order the opposite factors as $1,\ldots,\ell$. Let $H$ denote Shannon entropy in the chosen logarithm base. Define
$$s_j=H(X_j\mid X_1,\ldots,X_{j-1}),\qquad 0\le s_j\le\log|X_j|,\qquad \sum_js_j=\log|P|. \tag{5}$$
We will construct, for block length $k$ divisible by $|P|$, an exact local restriction of $H_P^{\otimes k}$ to a complete star with edge dimensions $R_j(k)$ satisfying
$$\lim_{k\to\infty}\frac1k\log R_j(k)=s_j. \tag{6}$$

Retain on the center only those length-$k$ words of elements of $P$ with each element occurring exactly $k/|P|$ times. At any prefix of $j-1$ opposite coordinate words that occurs in this joint type, the number of compatible $j$th-coordinate words which extend the prefix to its prescribed marginal joint type is exactly
$$
 R_j(k)=\prod_{u\in X_1\times\cdots\times X_{j-1}}
 \frac{(k\,p(u))!}{\prod_{x\in X_j}(k\,p(u,x))!}. \tag{7}
$$
All the counts are integers; empty count factorials are one. This follows by assigning, inside the positions with each prefix value $u$, the prescribed number of each next coordinate. Every next word counted by (7) has a completion to the full joint type: within the refined prefix positions allocate the remaining suffix labels according to the given counts on $P$. Thus the allowed prefix tree is **exactly regular at each depth**, even though different prefixes may share the same opposite-coordinate words. Stirling's formula yields (6).

The point is that we can rectangularize this physical prefix tree without a row-dependent operation on a shared factor. Work backwards from $j=\ell$ to $1$. Give all words in the current $j$th physical coordinate space distinct field labels $\lambda_x$, and apply the one common Vandermonde map
$$L_j(e_x)=(1,\lambda_x,\ldots,\lambda_x^{R_j-1})^{\mathsf T}\in F^{R_j}. \tag{8}$$
Every $R_j$-element subset of its columns is linearly independent. In particular for each fixed allowed earlier prefix, its $R_j$ actual children form an invertible submatrix of (8).

At depth $\ell$, the full physical center labels are independent for each prefix and each child. After applying (8) on factor $\ell$, apply the inverse change of coordinates **on the center block belonging to that earlier prefix**, mapping the child center coordinate to the dual vector of its Vandermonde column. The resulting block equals the identity pairing of $R_\ell$ new center labels with the new factor $\ell$; the earlier variables are untouched. Thus the whole tensor is now indexed by earlier prefixes together with an independent standardized last label.

Inductively assume depths greater than $j$ have been standardized, so the center basis is indexed by actual prefixes through $j$ and independent labels $s_{j+1},\ldots,s_\ell$. For each earlier prefix through $j-1$, apply (8) on the shared factor $j$ once, and use the inverse on the center's $R_j$-dimensional child block, tensored with identity on the later standardized center labels. The actual matrix identity is
$$
 \sum_{x\in\operatorname{children}(u)} D_{u,j}e_{(u,x)}\otimes L_je_x
   = \sum_{r=1}^{R_j}e_{(u,r)}\otimes e_r,
$$
where in the child basis $D_{u,j}$ is the inverse transpose of the corresponding Vandermonde submatrix. It is an allowed independent output change, since distinct earlier prefixes have disjoint center basis blocks. No map depends on a variable in a different factor. The earlier coordinate words therefore retain their exact incidences while depth $j$ becomes independent.

At termination the tensor is literally
$$
 \sum_{r_1,\ldots,r_\ell}e_{(r_1,\ldots,r_\ell)}^{(0)}
      \otimes e_{r_1}^{(1)}\otimes\cdots\otimes e_{r_\ell}^{(\ell)} ,
$$
a product of $\ell$ two-party identity wires centered at zero. This proves (6). In particular no asymptotic induced matching or semidirect-sum theorem is needed for the extraction. It is an exact sequence of local linear maps on each fixed joint-type tensor.

Over a finite base field use a sufficiently large finite algebraic extension for each fixed $k$ to supply the distinct labels of (8). Asymptotic subrank is unchanged by field extension, the classical field-independence lemma of Strassen (1988, Theorem 3.10, also used in Briët et al., Theorem 2.11). We may equivalently work throughout over an algebraic closure, and later descend the resulting numeric lower bound. Degeneration cannot decrease the available asymptotic subrank in the source: the classical coefficient-extraction/Strassen asymptotic restriction argument applies. These standard facts hold in arbitrary characteristic. Combining (4)--(7) gives for **each** mode $i$ an actual family of extracted stars with a fixed limiting edge vector $s_i\in\mathcal S_i(a)$. The family may depend on $T$ and the choice of opposite ordering; no simultaneous extraction on the same single copy is claimed.

## 3. Combine stars by a graph-min-cut schedule

The graph tensor associated with positive integer edge dimensions $D_{uv}$ is the product of two-party identities on its edges, regrouped at their vertices. Tensor products of these graph tensors multiply the dimensions on corresponding edges. The classical weighted minimum-cut formula is
$$
 \log\widetilde Q(\operatorname{GT}(D))=
  \min_{C\in\mathcal C}\sum_{\{u,v\}\text{ crossing }C}\log D_{uv}. \tag{9}
$$
For three parties this is the usual exact asymptotic subrank $\min(ab,bc,ac)$ of a rectangular matrix multiplication tensor (Strassen 1988, Eq. 4.6). For general graph tensors see Vrana--Christandl (2017), Theorem 1 and Section 3, and the explicit all-field weighted formulation and proof in Borowiecki, arXiv:2610.34273v3, Theorem B.5. We use (9) as a named graph-tensor result, not a new graph asymptotic rank claim.

Choose a probability vector $\lambda$ on the $d$ centers. Use tensor powers of $T$, allocated in proportions $\lambda_i$, and extract the center-$i$ star on its own copies as in Section 2. To make this formal, at any fixed common multiple block length $k$ choose rational $\lambda_i$ and integers of blocks in these proportions. Tensor the actual degenerations and restrictions; the resulting product is a graph tensor. Use (9), divide the logarithmic value by the number of source copies, and then take block lengths tending to infinity. By continuity and rational approximation of $\lambda$ this gives
$$
 \log\widetilde Q(T)\ge
 \max_{\lambda\in\Delta([d])}\min_{C\in\mathcal C}
 \sum_i\lambda_i\sum_{j\ne i} s_{ij}\mathbf1\{C\text{ separates }i,j\}.
 \tag{10}
$$
Each graph edge receives contributions from both possible centers, which add in log dimension. No independent spectral minimizer for different copies is assumed.

The ordinary finite zero-sum game minimax identity turns (10) into
$$
 \min_{w\in\Delta(\mathcal C)}\max_i\sum_{j\ne i}d_w(i,j)s_{ij}.
$$
For every $w$, the vector extracted from center $i$ is feasible for $\mathcal S_i(a)$ whether or not its entropy ordering was optimal. Replacing it by the minimum over that entire polytope only decreases the right hand side. This proves (2). The bound is constructive at the asymptotic level: the $\lambda$ can be chosen by a finite linear program after the pivot/entropy choices, and all star maps are physical.

The shape function in (1) is explicit: for each center sort the costs $d_w(i,j)$ and fill the cheapest edge capacities $a_j$ until total $a_i$. For any fixed pattern of these $d$ orderings, the formula for $p_i$ is linear in $w$, and the optimal $\max_i p_i$ is a linear program with order guard inequalities. Enumerating all such patterns solves (1) for any fixed $d$. Homogeneity is immediate. Continuity on the feasible shape cone follows from this sorted-fill formula (including ties), uniformly on the compact $w$ simplex, then minimizing.

For completeness $L_d(a)=0$ exactly when the parties admit a nontrivial bipartition with both sides themselves feasible for their local shapes (a singleton side is feasible only when its log dimension is zero). If such a cut exists, choose its point mass $w$ and all stars internal to the sides. Conversely, if the minimum is zero, every center has a feasible star supported only on pairs with $d_w(i,j)=0$. These pairs are equivalence classes of identical membership in every cut of positive weight. There are at least two classes, and each is internally feasible by the star capacities. Any union of classes is feasible; place some classes on each side.

## 4. Matching witnesses for all shapes and all fields

Fix a minimizing $w$ in (1) and choose a minimizing star split for every $i$. For a size parameter $N$ construct the integer-dimensional star $G_i$ with incident widths $D_{ij}=\lceil N^{s_{ij}}\rceil$. Its center dimension is $\Theta_d(N^{a_i})$ and its other dimensions are at most $2N^{a_j}$. Take the ordinary direct sum $G=\bigoplus_i G_i$, disjoint in every mode. These are explicit binary tensors over every field, with each local rank between $N^{a_i}$ and $O_d(N^{a_i})$.

We upper bound their **ordinary asymptotic subrank**, not just the value of a formal cut relaxation. Let $\operatorname{PR}$ be partition rank, the minimum number of terms each factored over some nontrivial cut. It is subadditive and does not increase under local restriction, and a diagonal tensor of length $r$ has partition rank $r$ over every field (Naslund 2020, Lemma 11). Thus $Q(X)\le \operatorname{PR}(X)$, and $\operatorname{PR}(X)$ is at most the matrix flattening rank across any cut.

The $m$-th tensor power of the displayed direct sum is a direct sum over center words $(i_1,\ldots,i_m)$ of graph tensors. Each component has flattening rank across $C$ equal to the product of the cut dimensions of its factors. Hence
$$
 Q(G^{\otimes m})\le
 \sum_{i_1,\ldots,i_m}\min_C \prod_{\nu=1}^m \operatorname{FR}_C(G_{i_\nu})
 \le
 \left(\sum_i\prod_C \operatorname{FR}_C(G_i)^{w_C}\right)^m. \tag{11}
$$
The first inequality is partition-rank subadditivity on these actual disjoint tensor components, the second is the elementary bound of a minimum by any weighted geometric mean. Since $\log\operatorname{FR}_C(G_i)$ is exactly the sum of logs of its star wires crossing $C$, the right hand side of (11) gives $\widetilde Q(G)\le d\,2^{d-1}N^{L_d(a)}$. Together with the lower bound and homogeneity/continuity, this proves sharpness in exponent for every fixed shape.

For the exact-integer-format version over an infinite field, start with the actual $n_i$ and natural logarithms $a_i$. Choose widths $D_{ij}=\lceil \exp s_{ij}\rceil\le n_j$; the center of $G_i$ has dimension at least $n_i$ and at most $2^{d-1}n_i$. In the direct sum each factor has total dimension at least $n_i$. Choose generic local linear maps to dimensions exactly $n_i$. For each individual flattening the full-rank condition is a nonempty Zariski open: isolate the star centered there by zeroing all other blocks, map its partner spaces injectively (their dimensions are at most their targets), and map the center onto its target. This witnesses the required nonzero minor polynomial for that one mode. The intersection of the finitely many nonempty opens is nonempty over an infinite field. The resulting tensor is concise in all target dimensions, is a restriction of $G$, and inherits (11), with bound $d\,2^{d-1}\exp L_d(a)$. The finite-field all-shape exponent witnesses already use literal binary coefficients and do not require this generic compression.

## 5. Exact closed form for order three

Write $a\ge b\ge c$ for the center log ranks of $A,B,C$; feasibility gives $a\le b+c$. In three parties the cut distribution consists of weights on the singleton cuts, so put
$$x=d_w(A,B),\quad y=d_w(A,C),\quad z=d_w(B,C).$$
These are exactly the triples $0\le x,y,z\le1$ with $x+y+z=2$ (cut weights are $1-z,1-y,1-x$). For example, if $x\le y$, cheapest-fill at $A$ gives $p_A=b x+(a-b)y$; if $y\le x$ it gives $p_A=c y+(a-c)x$. At $B$, if $x\le z$ then $p_B=b x$, otherwise $p_B=c z+(b-c)x$. At $C$ we have $p_C=c\min(y,z)$. We minimize the maximum of these three expressions on the price triangle.

Assume $b,c>0$ (if $c=0$, a cut separates a one-dimensional party and the result is zero). Write
$$F_0=\frac{bc}{2b+c-a}.$$
Note that $F_0\le a/2$ because $a(2b+c-a)-2bc=(a-c)(2b-a)\ge0$.

* If $x$ is the smallest edge price, swapping $y,z$ to make $y\le z$ cannot increase the maximum: it decreases $p_A$, leaves $p_B=b x$ unchanged, and preserves $p_C$. We may then scale $x,y$ down by $1/(x+y)$ and take $z=1$, since $x+y=2-z\ge1$ and the three expressions are nondecreasing in the first two prices while $z$ is already the largest. With $x=t$, $y=1-t$, $0\le t\le1/2$, the objective is
$$\max(a-b+(2b-a)t,\ c(1-t)).$$
The first is nondecreasing, the second nonincreasing, and they intersect on this interval at $t=(b+c-a)/(2b+c-a)$. Their common value is $F_0$.

* If $y$ is smallest, swapping $x,z$ when needed to arrange $x\le z$ can only decrease $p_A,p_B$ and preserves $p_C$: in the swapped case the old $p_B=c z+(b-c)x$ is at least the new $b z$. As before scale $x,y$ to sum one and take $z=1$. With $y=t$, $x=1-t$, $0\le t\le1/2$, the objective is $\max(a-c+(2c-a)t,\ b(1-t))$. If $a\ge2c$ it is minimized at $t=1/2$, giving $a/2\ge F_0$. Otherwise its intersection lies at $(b+c-a)/(b+2c-a)$ and the value is $bc/(b+2c-a)\ge F_0$.

* If $z$ is smallest, both $x,y$ are at least $z$ and at least $1-z$ (the other price is at most one). Thus $x,y\ge1/2$, and the $A$ star price is at least $a/2\ge F_0$.

These exhaustive cases prove (3), including all ties and boundary shapes. When $a=b=c$ the value is $a/2$. When $a=b+c$ it is exactly $c$, the smallest log local rank, so the universal lower and upper flattening bound coincide. Intermediate shapes interpolate by (3), with no asymptotic uncertainty in the worst-case exponent.

## 6. Prior-art boundary and exact verification

* Briët, Christandl, Leigh, Shpilka and Zuiddam, *Discreteness of asymptotic tensor ranks*, ITCS 2024, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2024.20 ; full Discrete Analysis 2025, https://arxiv.org/abs/2306.01718 . Theorem 1.8 and the following paragraph give the general cube-root lower and state uncertainty on optimality; Example 2.6 gives the square-root-scale upper; Theorem 1.9 holds for symmetric tensors, and Section 5 supplies a pivot-matching method. The final v4 discussion following Theorem 5.16 explicitly asks whether the square-root bound holds for general nonsymmetric concise tensors (https://pure.uva.nl/ws/files/309641788/2306.01718v4.pdf). Our backward conditional-type star extraction and minimax schedule apply to **all** tensors, resolve the sharp general exponent, and identify the complete shape frontier.
* Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 375/376 (1988), Theorem 3.10 (field extension invariance) and Eq. 4.6 (matrix multiplication subrank). The degeneration-to-asymptotic-restriction argument is classical. Our new physical reduction does not use a recent rank upper bound.
* Vrana–Christandl, *Entanglement distillation from Greenberger–Horne–Zeilinger shares* (2017), https://arxiv.org/abs/1603.03964 , Theorem 1, weighted graph/hypergraph min-cut formula; see also Christandl–Vrana–Zuiddam, https://arxiv.org/abs/1609.07476 , Theorem 1.44 and the arbitrary-field weighted graph theorem with its coordinate proof in https://arxiv.org/html/2610.34273v3 (Appendix B, Theorem B.5). The cited all-field graph theorem concerns graph tensors; Section 2 reduces **arbitrary** tensors to usable stars, rather than assuming a graph format. For order three the classical Strassen formula suffices.
* Naslund, *The partition rank of a tensor and k-right corners*, JCTA 174 (2020), https://arxiv.org/abs/1701.04475 , Lemma 11 (diagonal tensors), supplies the standard upper-bound certificate in (11).
* Li, *Semidirect sums of tensors and the matrix multiplication exponent*, https://arxiv.org/abs/2611.04175 , Theorems 2.1 and 2.8, gives a recent general semidirect untwisting theorem. In the special independent-center incidence graph (4), we give a different, direct exact Vandermonde construction, sequentially at arbitrary order, with no polynomial-multiplication catalyst or semidirect inequality. In particular our upper/lower theorem does not follow from assuming a new spectral edge-weight domain for arbitrary tensors.

Fresh current primary searches (including 2025–26 arXiv/Hexagon/GitHub) found no equal-scope general square-root lower or full local-shape frontier; the named 2025 paper still gives the cube-root result. We do not claim a new min-cut theorem for graph tensors, an exact finite constant for the minimum balanced format, or a new ordinary matrix multiplication exponent.

The accompanying standard-library Python verifier has 574,611 exact controls, including 480 physical pivot degenerations, 46 actual backward conditional-type rectangularizations (through five parties), 463,892 literal nonzero contraction addends, 16,369 inverse-block cells, 94 closed-form three-mode price LPs, 147 exact primal/dual cut schedules, 213 actual graph-star cut flattening ranks and 65 higher-order zero-criterion cases. Independent hostile review of the full proof passed; the exact verifier reproduced byte-identically on independent runs. Run bash replay.sh. The finite controls complement, not replace, the mathematical proof.
