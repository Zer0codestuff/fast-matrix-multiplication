# Sharp asymptotic strong list coloring and exact prime Ore-degree thresholds

**Theorem.** Let \(G\) be a finite simple graph, and let \(p\) be an odd prime with
\[
  p>\theta(G):=\max_{uv\in E(G)}(d_G(u)+d_G(v))
\]
(the maximum is zero for an edgeless graph). Let \(H\) make every part of an arbitrary partition of \(V(G)\) of size at most \(p-1\) a clique. Then the graph polynomial of the simple union \(G\cup H\) has a coefficient nonzero modulo \(p\) with all exponents at most \(p-2\). Consequently
\[
 \operatorname{AT}(G\cup H)\le p-1,\qquad
 \chi_{\rm list}(G\cup H)\le p-1.
\]
In particular, for any \(\Delta\ge1\) with \(2\Delta+1\) prime, the Strong \(2\Delta\)-Colorability Conjecture and its list-coloring and Alon–Tarsi strengthenings hold for every graph of maximum degree at most \(\Delta\). For general \(\Delta\), the least odd prime \(p>2\Delta\) gives the displayed conclusion. By the prime number theorem the **strong chromatic number, the strong list chromatic number, and the strong Alon–Tarsi bound are at most \((2+o(1))\Delta\)** uniformly in graph order, with NO extra colors at the prescribed part width \(p-1\). This resolves the sharp asymptotic unrestricted strong coloring problem; the exact arbitrary-composite \(2\Delta+1\) endpoint remains open here.

The same statement bounds the palette for arbitrary smaller parts by the least such prime satisfying \(p-1\ge\) their maximum size. The Ore-degree form is stronger than the maximum-degree statement. This is a pure graph-coloring theorem, not an algorithm for finding the coloring, a measured computer-performance result, or a claim about unrelated algebraic problems.

## 0. Direct prior and novelty

Aharoni–Berger–Ziv, *Independent systems of representatives in weighted graphs*, Combinatorica 27 (2007), 253–267, DOI 10.1007/s00493-007-2086-y, formulate the strong \(2\Delta\) conjecture and its list counterpart (Conjecture 5.4) and prove the fractional analogue. Haxell, *An improved bound for the strong chromatic number*, JGT 58 (2008), 148–158, DOI 10.1002/jgt.20300, proves the unrestricted asymptotic coefficient \(11/4\). Lo–Sanhueza-Matamala, arXiv:1711.08214, prove coefficient 2 for \(\Delta\) at least a fixed positive fraction of the order (not all orders). Fleischner–Stiebitz constructions demonstrate the coefficient 2 is necessary in the worst case; see the introduction of the latter paper.

Heddon, *Strong 4-Choosability of Graphs of Maximum Degree at Most Two via C5-Orthogonality in SL2(F5)*, https://hexagonmath.org/pdf/2612.03958v1 (December 2026), Theorems 1.1–1.2, proves the full \(\Delta=2\) case via modular polynomial factorization and a canonical cubic padding by necklaces, prism and corner components. We directly generalize his elementary cyclic-basis and coefficient factorization to every odd prime in Section 1. **The new step is Sections 2–3:** instead of a specialized graph padding, arbitrary graph brackets admit a split directional removal with an explicit adjoint within the span of graph brackets. A double copy translates this into a nonzero central coefficient for all partitions; its proof does not depend on connected components or a bounded order.

The Davis public author audit, https://itsdavis.com/solved-conjectures/results/strong-colorability/audit/ (checked December 30, 2026), explicitly proves the different \((1+o(1))\max\{k,2d\}\) bound on the number of colors when part width \(k\) is fixed separately, allowing extra colors. It explicitly does not claim even asymptotic strong coloring, for which the palette must equal the actual part width, or list coloring. This earlier result is credited, not conflated with the theorem here. Targeted current arXiv, GitHub, and December 2026 primary Hexagon searches found no equal-scope general-prime, Ore-degree, or unrestricted asymptotic strong-list result. The ordinary strong-coloring result at \(\Delta=2\) is prior, not a new claim.

## 1. Elementary mod-p bracket pairing

Work over \(\mathbb F_p\), put \(m=p-2\), and use binary homogeneous variables \((x_v,y_v)\) at each vertex. Write
\[
 [uv]=x_uy_v-y_ux_v,\qquad P_G=\prod_{uv\in E(G)}[uv],
\]
orienting the edges arbitrarily. In a multigraph product parallel brackets may repeat; orientation changes only sign. Let \(S_d\) be homogeneous binary forms of degree \(d<p\), with basis \(e_i=x^iy^{d-i}\), \(0\le i\le d\). Define a nondegenerate pairing by
\[
 B_d(e_i,e_j)=\begin{cases}(-1)^i/\binom di,&i+j=d,\\0,&\text{otherwise.}\end{cases}
\]
It is the normalized pairing inherited from the alternating form on the two-dimensional space: on the symmetric tensors of \(d\) factors use the symmetric average of the monomial tensors (possible because \(d!\ne0\)). Directly there are \(\binom di\) equal nonzero terms per complementary pair of averages, giving this formula with the sign convention \(B_1(x,y)=-1\), \(B_1(y,x)=1\). Thus it is invariant under determinant-one substitutions, in particular \(x\mapsto x+y,\ y\mapsto y\); and \(B_d\) is \((-1)^d\)-symmetric. All multi-vertex pairings below are literal tensor products of these pairings.

For \(d=m=p-2\), write \(w_i=(-1)^i/\binom mi\). Reduction of the binomial coefficients gives the particularly simple identity \(w_i=1/(i+1)\) since \(\binom{p-2}i=(-1)^i(i+1)\) in the field.

### 1.1. The cyclic basis

Set \(V=S_m\), and let \(u\) act on \(V\) by the substitution above, so \(u^p=1\). Dehomogenize the individual forms by \(y_v=1\) within this fixed degree. On two slots let \(e=(x_0-x_1)^m\). It is \(u\)-fixed and its self-pair is
\[
 (B_m\otimes B_m)(e,e)=m+1=-1.
\]
Indeed complementary terms have product of signed binomial coefficients canceled by the two pairing weights, giving \(1\) for each index.

For \(r=0,\ldots,m-1\) and \(s\in\mathbb F_p\) set
\[
 g_{r,s}=(x_0+s)^{r+1}(x_1+s)^m.
\]
They are the translates by \(u^s\) of monomials of total dehomogenized degree greater than \(m\), hence orthogonal to \(e\): the product pairing matches total dehomogenized degree \(2m\), and all terms of \(e\) have degree \(m\). Invariance transfers the orthogonality to every translate.

These \(pm\) vectors are independent. If a nonzero array of coefficients gave a dependence, repeatedly apply the cyclic difference \(c_{r,s-1}-c_{r,s}\), which preserves dependence and has \(p\)-th power zero. Its last nonzero iterate would be constant in \(s\). For such a putative dependence, extract the coefficient of \(x_0^j x_1^0\) for \(0\le j<m\). For \(j\le r+1\) the field sum of the corresponding monomial in \(s\) has exponent \(p-1+r-j\), between 2 and \(2p-4\), and is zero unless \(r=j\), when it is \(-1\). Terms with \(j>r+1\) are identically zero. The resulting coefficient matrix is diagonal with entries \(-(r+1)\ne0\). Thus constant coefficients all vanish, contradiction.

There are \(1+pm=(p-1)^2=\dim(V\otimes V)\) basis vectors including \(e\). They give one fixed line and \(m\) freely cyclic orbits.

### 1.2. Factorization in arbitrary even arity

On \(2t\) slots pair consecutive variables; put
\[
 B=B_m^{\otimes 2t},\qquad \pi(Z)=(-1)^t B(e^{\otimes t},Z).
\]
In particular \(\pi(e^{\otimes t})=1\). On a two-slot monomial the local functional is
\[
 I_m(x_0^i x_1^j)=\begin{cases}w_i,&i+j=m,\\0,&\text{otherwise.}\end{cases}                 \tag{1}
\]
This follows immediately from the signed binomial expansion of \(e\) and the weights: its pairing with the monomial is \(-w_i\) when the indices complement.

If \(Z\) is fixed by the simultaneous \(u\) on all slots and \(A\) is any invariant linear functional, then
\[
 A(Z)=\pi(Z)A(e^{\otimes t}).                                      \tag{2}
\]
Induct on \(t\), the zero-slot case being scalar. Expand the last two slots in the basis above. The coefficient on \(e\) in the preceding slots is invariant. The coefficients on each \(g_{r,s}\) cycle under simultaneous \(u\); hence their contributions to \(A\) are all equal and sum to zero. Apply induction to the coefficient on \(e\), first using \(\pi\) itself and then the arbitrary \(A\) restricted to tensors ending in \(e\). This proves (2). In particular, for invariant tensors \(Z,W\),
\[
 B(Z,W)=(-1)^t\pi(Z)\pi(W).                                       \tag{3}
\]
A permutation \(\sigma\) of slots commutes with \(u\). By (2), its action on the projected invariant space is multiplication by \(\pi(\sigma e^{\otimes t})\). These scalars form a character (apply it to the invariant tensor \(\tau e^{\otimes t}\)); the character is nonzero because permutations are invertible. A swap of the first consecutive pair negates \(e\), as \(m\) is odd. Conjugacy and generation by transpositions give
\[
 \pi(\sigma Z)=\operatorname{sgn}(\sigma)\pi(Z).                 \tag{4}
\]
All of this is the general-prime version of the directly credited Heddon mod-5 calculation, with the displayed explicit orbit basis.

### 1.3. Central coefficients against arbitrary clique factors

Let \(\Gamma\) be any loopless \(m\)-regular multigraph on \(N=b(p-1)\) slots, and \(H\) any \(K_{p-1}\)-factor on those slots. Both products are invariant under simultaneous translation. Write their dehomogenized forms with the same names. In the coefficient
\[
 c=[\prod_v x_v^m] P_\Gamma P_H
\]
every monomial from \(P_H\) has exponents \(0,\ldots,m\) permuted in each clique block (the elementary Vandermonde expansion). Its complementary exponents in \(P_\Gamma\) have the same property. Hence the product of the pairing weights on each summand is \(W^b\) for the nonzero field scalar \(W=\prod_{i=0}^m w_i\). Comparing the coefficient sum with the pairing and applying (3) gives
\[
 c=W^{-b}(-1)^{N/2}\pi(P_\Gamma)\pi(P_H).                         \tag{5}
\]

Here \(\pi(P_H)\ne0\). For one clique put its \((p-1)/2\) vertex pairs in consecutive order. In the Vandermonde expansion the only terms retained by (1) assign complementary exponents \(i,m-i\) to each pair. The unordered complementary exponent pairs are all distinct, and can be assigned to the vertex pairs in \(((p-1)/2)!\) ways, with \(2^{(p-1)/2}\) orientations of the exponents. Every term has the same nonzero signed product: swapping two pairs changes the permutation by an even sign, and swapping within a pair reverses both the Vandermonde sign and the pairing weight (because \(w_{m-i}=-w_i\)). The number of terms is nonzero modulo \(p\). For disjoint cliques the functional is a product on consecutively arranged blocks; arbitrary block placement follows from (4). This proves the claim without any graph counting assumption.

## 2. Arbitrary graph products admit a split removal, within the graph-product span

This is the main new construction. Write \(D=[uv]\) and define
\[
 \Omega=\partial_{x_u}\partial_{y_v}-\partial_{y_u}\partial_{x_v}.
\]
It decreases both vertex degrees by one (take the zero operator if a degree is zero). The operators on homogeneous forms have coefficients in the prime field. Multiplication \(M\) by \(D\) increases those two degrees by one.

For degrees \(a,b\ge0\), suppose \(a+b+2\le p-1\). On \(S_a\otimes S_b\), the map \(T=\Omega M\) is invertible, with a polynomial inverse in \(T\). In fact on any homogeneous \(F\) of bidegree \(a',b'\), the product rule and Euler's homogeneous identities give
\[
 \Omega(D^k F)=k(a'+b'+k+1)D^{k-1}F+D^k\Omega F.                  \tag{6}
\]
For \(k=1\) expand the derivative terms, obtaining \(a'+b'+2\); the general identity follows by induction. Use the descending filtration
\[
 F_j=D^j(S_{a-j}\otimes S_{b-j}),\quad 0\le j\le \min(a,b),
 \qquad F_{\min(a,b)+1}=0 .
\]
For an element \(D^jF\) of \(F_j\), (6) on \(\Omega(D^{j+1}F)\) shows \(T\) acts by the scalar
\[
 c_j=(j+1)(a+b-j+2)
\]
modulo \(F_{j+1}\). Both factors are positive integers less than \(p\); the first is at most \(\min(a,b)+1\). Hence \(\prod_j(T-c_j)=0\), and the polynomial has nonzero constant coefficient, proving the stated inverse. No assumption of diagonalizability is needed. Consequently
\[
 L=T^{-1}\Omega:S_{a+1}\otimes S_{b+1}\longrightarrow S_a\otimes S_b,
 \qquad LM=1.                                                      \tag{7}
\]

We give all the graph-product details of its dual, to avoid using a general invariant spanning theorem. The adjoint of \(M\) for the pairings \(B_d\) above is exactly \(\Omega/((a+1)(b+1))\). To check, in the first summand \(x_uy_v\) of \(D\) the complementary indices correspond to the \(-\partial_{y_u}\partial_{x_v}\) summand of \(\Omega\); their weights satisfy
\[
 w^{(a+1)}_{i+1}=-\frac{i+1}{a+1}w^{(a)}_i,\qquad
 w^{(b+1)}_j=\frac{b+1-j}{b+1}w^{(b)}_j .
\]
The other summand is checked by the reversed roles. The total symmetry sign of the bilinear pairing is unchanged when two degrees increase by one, so taking the adjoint back gives \(\Omega^*=(a+1)(b+1)M\). Thus \(L^*\) is a finite linear combination of compositions of \(M,\Omega\) between the proper degrees (adjoint of the polynomial inverse from (7)). The operations at the other vertices are identities.

Each of these operations preserves the span of products of brackets at its output degrees. For \(M\) this is immediate. For \(\Omega\), distribute the two derivatives among graph factors. If they hit the very same bracket \([uv]\), its contribution is \(2\). If they hit distinct brackets, after orienting them \([ui]\) and \([vj]\) (orientation may introduce signs), their contribution is the bracket \([ij]\), multiplied by the factors not differentiated. Indeed the two products of first derivatives give \(y_i(-x_j)-(-x_i)y_j=[ij]\). This remains valid if a chosen factor contains both \(u,v\): the derivatives are assigned to individual factors, with every product-rule assignment counted. If \(i=j\), the bracket vanishes. Loops are therefore never required. This proves closure for all finite graph products, including parallel edges.

Now order the edges of the given \(G\) arbitrarily, start with the degree-zero scalar, and multiply by the successive brackets. At a new edge \(uv\), the prior degrees \(a,b\) satisfy \(a+b+2\le d_G(u)+d_G(v)\le\theta(G)\le p-1\). Thus every multiplication admits (7). Compose the left inverses in reverse edge order to obtain a scalar linear functional \(\Lambda\) with \(\Lambda(P_G)=1\). Taking its adjoint on \(1\) in the scalar pairing gives a tensor \(X\) at the final degrees \(d_v=d_G(v)\) satisfying
\[
 (\bigotimes_v B_{d_v})(P_G,X)=1.                                  \tag{8}
\]
By the explicit graph-product closure, \(X\) is a finite linear combination of homogeneous bracket products of exactly those vertex degrees. Such a product is the polynomial of a loopless multigraph \(R\) on the same vertices, with degree exactly \(d_v\) at every vertex; isolated vertices contribute the scalar. Since (8) is nonzero, at least one such product satisfies
\[
 (\bigotimes_v B_{d_v})(P_G,P_R)\ne0.                              \tag{9}
\]
This is an existence argument and need not enumerate the linear combination. It is the only selection of \(R\) in the proof.

## 3. Double-copy padding to make the central coefficient nonzero

First pad the given parts with isolated vertices to size \(p-1\), assigning them arbitrary lists if needed; the degree bound is unchanged. Let the resulting number of vertices be \(n\), a multiple of \(p-1\). Every nonisolated vertex has \(d_v\le p-2=m\) since any incident neighbor has degree at least one; isolated vertices satisfy it too. Empty graphs and empty products cause no difficulty.

Create two disjoint copies of the vertex set. On the first place \(G\); on the second place the multigraph \(R\) from (9). Join each vertex \(v\) to its copy \(v'\) by exactly \(k_v=m-d_v\) parallel edges, possibly zero. The resulting loopless multigraph \(\Gamma\) is \(m\)-regular: both original and copy degrees are \(d_v\). Enumerate slots in consecutive original/copy pairs, and orient vertical brackets \([vv']\). On the doubled set take the \(K_{p-1}\)-factor \(H'\) consisting of the prescribed partition cliques on the first copy and ANY such partition on the second.

We compute \(\pi(P_\Gamma)\) using (1) on the doubled pairs. For one vertex with \(d=d_v\), \(k=m-d\), and indices \(0\le i,j\le d\), the local functional is zero unless \(i+j=d\). In the latter case the pair polynomial has factor \((x-x')^k\), and the local functional is
\[
 \begin{aligned}
 I_m((x-x')^k x^i(x')^j)
 &=\sum_{r=0}^k(-1)^{k-r}\binom kr\frac1{i+r+1}\\
 &=(-1)^k\frac{i!k!}{(i+k+1)!}
  =d!k!\,\frac{(-1)^i}{\binom di}.                              \tag{10}
 \end{aligned}
\]
The middle identity holds over the rationals by expanding and integrating \(t^i(t-1)^k\) on \([0,1]\), or by elementary finite differences. All denominators through \(i+k+1\le p-1\) are invertible. The last identity uses \(i+k+1=p-1-j\), \(1/(p-1-j)!=(-1)^{j+1}j!\) modulo \(p\) by Wilson's theorem, and \(k+j+1-i=m+1-2i\) even. Therefore
\[
 \pi(P_\Gamma)=\left(\prod_v d_v!\,k_v!\right)
       (\bigotimes_v B_{d_v})(P_G,P_R)\ne0.                       \tag{11}
\]
All degrees and factorials lie below \(p\). By (5) with \(H'\), the actual product \(P_\Gamma P_{H'}\) has nonzero coefficient at \(\prod_w x_w^m\) on the doubled vertex set.

The graph polynomial of the original simple graph \(G\cup H\) divides this product, up to arbitrary orientations: every original edge occurs in \(P_\Gamma\) or \(P_{H'}\), and shared edges can be taken once. All factors are ordinary dehomogenized graph brackets \(x_a-x_b\); the product of remaining factors is a polynomial with nonnegative exponents. Since the coefficient of \(\prod_w x_w^m\) in the divisible product is nonzero, at least one monomial of its original graph-polynomial factor has nonzero coefficient with every original exponent at most \(m\). Restricting away the initially padded isolated vertices (whose only added edges are their clique edges) again uses polynomial divisibility by the original unpadded graph polynomial, with the same bound.

The resulting nonzero coefficient modulo \(p\) is nonzero as an integer coefficient. The original graph polynomial is homogeneous of total degree the number of edges. Combinatorial Nullstellensatz over the rationals therefore implies nonvanishing on some point from any assigned lists each of size \(m+1=p-1\) (inject their finite union into the rationals). Such a point is a proper list coloring because no graph bracket vanishes. For uniform lists at width \(p-1\), each clique uses all colors exactly once, with no extra colors. The worst-case lower coefficient 2 for the strong chromatic number is classical as credited above; hence the leading coefficient of the new unrestricted upper bound is sharp. The construction provides a certificate of existence, not an asserted efficient procedure for extracting \(R\), the nonzero monomial or the coloring.

## 4. Exact reproducibility and scope

The standard-library Python companion checks the literal finite identities used in the proof: all local filtered differential steps and polynomial left inverse coefficients, the signed adjoints and graph-product derivative rule; the elementary cyclic orbit basis controls; the double-copy factorial factors (10), and actual small graph bracket products with nonzero dual-copy contraction even for different partitions. Tests are finite exact arithmetic, not estimates of asymptotic runtime or substitutes for the proofs. No hardware claim.
