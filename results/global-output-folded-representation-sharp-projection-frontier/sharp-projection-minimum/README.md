# Arbitrary output-projected matrix multiplication: the sharp minimum, and a barrier even to global output folding across representation blocks

28 December 2026. **Two theorems.** Both make no implementation-specific assumptions about FFT algorithms. The new spectral consequences explicitly depend on Baitian Li's November 2026 untwisting / semidirect-sum theorem and the Vassilevska Williams late-2026 exact rectangular exponent theorem. The elementary reshuffle inequality is unconditional.

**Theorem A (sharp minimum across arbitrary output subspaces).** Suppose both inputs of an \(a\)-by-\(b\) times \(b\)-by-\(c\) matrix product are independently arbitrary and only \(q\) linearly independent measurements of its \(ac\) output entries are required, where \(1\le q\le ac\). Write \(A=\log a,B=\log b,C=\log c,Q=\log q\), all natural logarithms, and
\[
x_*=\operatorname{clamp}(Q/2,\ \max(0,Q-C),\ \min(A,Q)),\qquad y_*=Q-x_*.
\]
Let \(\omega_F\) denote the homogeneous, symmetric rectangular exponent function over the field. For every choice of the \(q\)-dimensional output measurement space, its actual asymptotic rank is at least
\[
\exp(\omega_F(x_*,B,y_*)).                                             \tag{1}
\]
Conversely, some coordinate output measurement space has asymptotic rank at most **four times** (1), with exact equality in the minimum when \(e^{x_*},e^{y_*}\) are integers. This gives the sharp asymptotic minimum over *all* oblique output subspaces, all ambient rectangles, and all \(q\), not merely power-law limits or generic output maps. It is not a statement of the maximum across output subspaces or a finite exact-rank upper.

Under the named exact rectangular exponent, for independently arbitrary \(d\)-square products and \(q\) independent measurements, \(d\ge2\), the lower specializes to
\[
d\,\sqrt q\,\exp\!\left(\frac{(\log q)^2}{16\log d}\right).               \tag{2}
\]
It is exact for the least possible asymptotic rank whenever \(q\) is a perfect square, and is sharp within factor four for every \(q\). Geometric border rank and exact rank are each at least the displayed value for every projection. At \(q=d^2\) it gives \(d^{9/4}\); at \(q=1\) it gives \(d\).

**Theorem B (globally folded output primitive).** Consider a finite family of square blocks of sizes \(d_l\). Unlike our previous result, the computational primitive does **not** have to return independent per-block outputs or even separate per-block measurements. It may compute the single common-output map
\[
S((P_l)_l,(Q_l)_l)=\sum_l L_l(P_lQ_l)
\]
by any fused formal arithmetic or bilinear algorithm, where all entries of the \(P_l\)'s and \(Q_l\)'s are independently arbitrary. A subsequent reduction may feed encodings of the common original inputs to these blocks. Require just one original input encoder to have the representation-style entry factorization \(B_{jk}\mapsto W^{(l)}_j X^{(l)}_k\); the other is arbitrary linear, and all \(L_l\) are arbitrary common-output linear maps. Exact or geometric/analytic border realization of the target is permitted.

Put \(D=ac\). Under the named recent inputs, for every \(0<u<1/2\),
\[
\widetilde R(S),\ \underline R(S),\ R(S)
    \ \ge\ D^{1-u^2}\,b^{u(1+u)/2}.                                   \tag{3}
\]
Formal scalar arithmetic work of the independently populated but globally folded primitive is at least half the right side. At the critical thin shape \(a=c=N,b=\lfloor\sqrt N\rfloor\), choose \(u=1/14\); this gives
\[
\Omega(N^{\,2+1/112}).                                                \tag{4}
\]
The bound holds for arbitrary selected finite-dimensional representations of an arbitrary finite or infinite group, exact and border-separating functions of the ITCS 2025 framework, even if an algorithm computes only the globally summed final separators without obtaining any intermediate block products. In particular it covers arbitrary output-linear restrictions of a finite group convolution on *arbitrary full group-algebra inputs* over a nonmodular splitting field, whenever that restriction supplies the required target multiplication. It does NOT force the cost of the independent source primitive on an algorithm which exploits the jointly encoded **restricted input domain** instead. It does not cover STPP, arbitrary nonfactorized encoders, modular group algebras outside this factorization, support rank, or ordinary matrix multiplication itself.

The globally folded bound below is superseded at critical width by the [ordered global torus theorem](../global-torus-prefix-rigidity/README.md), which requires only the square exponent. The sharp projection minimum is unchanged. This is a larger computational model than the earlier full- and partial-independent-output barriers of \(N^{33/16}\), published at [commit abb70b80](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/abb70b80). The smaller exponent in (4) pays for genuine output fusion; no rank additivity of a semidirect sum is assumed.

## 0. Direct state of the art and dependencies

* Schoen­hage's 1981 partial multiplication result addressed specified input sparsity; Vrana, [Partial and weighted matrix multiplication, arXiv:2408.15728](https://arxiv.org/abs/2408.15728), Proposition 4.7 and the subsequent capacity theorem, directly characterizes the achievable shape region of support images by the entropy polymatroid, including the conditional-entropy corner rates. This is substantial prior on coordinate patterns, not newly claimed.
* Li, [Semidirect sums of tensors and the matrix multiplication exponent, arXiv:2611.04175v1](https://arxiv.org/html/2611.04175v1), Theorem 2.1 untwists an isomorphism family even on a shared factor. Theorem 2.8 gives the semidirect spectral inequality with the exponent of the wire **opposite the shared party**. Lemma 2.9 and Theorem 2.11 strengthen the support-rank and partial-weighted volume consequences of Vrana's work. We use exactly these recent results, and credit the underlying OpenAI September/October polynomial separation lemmas as Li does. The contribution of Theorem A is the arbitrary linear output projection, its full shape-sensitive minimum and matching upper; the contribution of Theorem B is the application of two different opposite-wire exponents to globally folded representation measurements.
* [Vassilevska Williams, The exponents for rectangular matrix multiplication are also tight](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf), 2026, Theorem 1, Corollary 2, §4 and §4.1: exact rectangular exponent over every field. This is the explicitly named conditional recent mathematical input. For sorted \(x\ge y\ge z\ge0\), its formula is \(x+y\) when \(z\le xy/(x+y)\), and \((xy+xz+yz)^2/(4xyz)\) otherwise. Its proof uses the contact tripod existence theorem (Lemma 3); equivalently here we obtain the particular simultaneous spectral weights from the gradient of its exact support function. No unrelated geometric extension hypothesis.
* Cohn et al., [Finite matrix multiplication algorithms from infinite groups, ITCS 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/html/LIPIcs.ITCS.2025.18/LIPIcs.ITCS.2025.18.html), §2.1 Definition 2.1 and Theorem 2.2 proof, §2.2 Theorem 2.6. A separating function is an arbitrary linear combination of the entries of selected representation products. Our new scope allows globally folded evaluation of exactly that linear combination on independent representation inputs, rather than charging the full independent output block bank as in our prior result. The 2003/2005 Cohn–Umans and Cohn–Kleinberg–Szegedy–Umans single and simultaneous TPP framework and the 2023 matrix-group obstruction are distinct from the present structural rank argument. No STPP bound is claimed.
* The late December [universal three-factor exponent theorem of Alman–Conner–Michałek–Vassilevska Williams](https://hexagonmath.org/2612.05793v1) and [three-group formula of Yan–Gan](https://hexagonmath.org/2612.05934v1) concern the **maximum** rank of arbitrary tensors of prescribed format, not the least rank of output projections of a specified multiplication tensor. We do not confuse those extrema.

On 28 December we searched arXiv, GitHub, and current 2025–26 direct primary sources for shape-sensitive projected MM rank, output subspaces, shared-output representation separation, and folded/partial group-convolution barriers. Vrana and Li cover the entropy shape rates for coordinate support (explicitly credited), but the searches did not locate the arbitrary-output-subspace minimum with its matching upper, or the shared-output source barrier (3)–(4). The prior-art gate was repeated after the proof. This is a bounded search, not an absolute precedence assertion.

## 1. Output projection: coordinate torus and the literal entropy shape

Work initially over an algebraically closed field, which is infinite. Denote by \(\phi\) an ordinary spectral point. Its values on rectangular MM are
\[
\phi(M_{a,b,c})=a^{\theta_a}b^{\theta_b}c^{\theta_c},
\qquad 0\le \theta_a,\theta_b,\theta_c\le1,
\]
where \(\theta_a\) is the A-output wire, \(\theta_b\) the A-B wire, \(\theta_c\) the B-output wire. By spectral duality, the supremum of the linear forms in these weights on real logarithmic dimensions is precisely \(\omega_F\); integer dimensions and positive real logarithms are related by padding and tensor powers. For clarity, for scale \(h\) use \(\lfloor e^{hA}\rfloor\), etc.; their logarithms divided by \(h\) converge uniformly in the weight pairing because all three \(\theta\)'s lie in \([0,1]\).

Let \(T_L\) be product followed by a rank-\(q\) measurement matrix \(L\). Row-reduce \(L\) to echelon with leftmost pivot entries 1, using output basis change. Number coordinates \((i,k)\) zero-based by \(r=ci+k\). Multiply column \(r\) by \(t^r=t^{ci}t^k\), realized by scaling rows of the first input and columns of the second input respectively. On the row whose pivot is \(r_s\), multiply by \(t^{-r_s}\). All nonzero entries are polynomial powers \(t^{r-r_s}\) with nonnegative exponents. At \(t=0\) the output map consists exactly of the \(q\) pivot coordinates \(E\subseteq[a]\times[c]\). This is an explicit local degeneration \(T_L\rightsquigarrow T_E\), and \(\phi(T_L)\ge\phi(T_E)\). As in our published output projection lemma, this follows by tensor-power polynomial interpolation, using \(O(h)\) copies for the \(h\)th power; no assumption of analytic continuity of a spectral point is needed.

For each nonempty row \(i\) of \(E\), let \(s_i\) be its number of neighbors, and let \(T_i\) be the contribution to \(T_E\) from this row. Its A and output variables are disjoint from those of every other row, and B variables are shared, possibly through different column subsets. It is isomorphic (after removing unused coordinates) to \(M_{1,b,s_i}\). This is exactly a semidirect sum sharing the B mode. Li Theorem 2.8 hence gives, when \(\theta_a>0\),
\[
\phi(T_E)^{1/\theta_a}\ge\sum_i \phi(T_i)^{1/\theta_a}
 =b^{\theta_b/\theta_a}\sum_i s_i^{\theta_c/\theta_a}.                 \tag{5}
\]
The exponent for this semidirect sum is \(\theta_a\), the A-output wire, not \(\theta_b\). Alternatively, the shape bound below is the corresponding conditional-entropy corner of Vrana's capacity theorem followed by Li Lemma 2.9.

Take \(p_i=s_i/q\), \(x=H(p)=-\sum p_i\log p_i\), and \(y=\sum p_i\log s_i\). Then \(x+y=\log q\), \(0\le x\le\log a\), \(0\le y\le\log c\). Weighted AM–GM applied to \(\sum_i p_i(s_i^{\theta_c/\theta_a}/p_i)\) yields
\[
\log\phi(T_L)\ge\log\phi(T_E)\ge \theta_a x+\theta_b\log b+\theta_c y.   \tag{6}
\]
For \(\theta_a=0\), simply restrict to the row of largest degree; its \(\log\)-value \(\theta_b\log b+\theta_c\max_i\log s_i\) still gives (6). The same \(x,y\) are fixed by the coordinate mask, not by the maximizing spectral point. Thus maximizing (6) over the spectrum proves
\[
\log\widetilde R(T_L)\ge\omega_F(x,\log b,y).
\]
No linear-output subspace is being assumed to consist of coordinate projections: the explicit torus degeneration handles this.

## 2. The least-cost output shape and exact minimization

Every \(x\) in (6) lies in the interval in Theorem A, since \(x+y=Q\). The function \(x\mapsto\omega_F(x,B,Q-x)\) is convex as a supremum of linear forms, and is symmetric about \(Q/2\) by swapping the two exterior physical indices. A convex function symmetric about a center is nondecreasing along either outward ray, so its minimum over the interval is at the clamped midpoint \(x_*\). This proves (1).

Conversely, take \(u_0=e^{x_*}\), \(v_0=e^{y_*}\), and \(u_1=\lceil u_0\rceil\le a\), \(v_1=\lceil v_0\rceil\le c\). Integer bounds \(a,c\) ensure the two ceilings fit. Their product is at least \(q\). Select any \(q\) coordinate outputs from this \(u_1\) by \(v_1\) rectangle. Its tensor is a restriction of \(M_{u_1,b,v_1}\) and its asymptotic rank is at most that tensor's asymptotic rank. Since each rounded dimension is at most twice its unrounded value, every spectral point increases by at most \(2^{\theta_a+\theta_c}\le4\) relative to the real logarithmic shape. Maximizing over the same spectrum proves the constant-factor upper. If both are integers, their product is exactly \(q\) and keeping the complete smaller rectangle gives equality. These are asymptotic rank bounds, not uniform finite rank algorithms with a specific constant.

For square ambient multiplication \(a=b=c=d\), the ideal exterior logarithms are \(Q/2,Q/2\); the inner logarithm is \(L=\log d\ge Q/2\). The nonflat expression of Vassilevska Williams reduces to
\[
\omega_F(Q/2,L,Q/2)=L+Q/2+Q^2/(16L)
\]
for \(Q>0\): insert \(x=y=Q/2\), or use Corollary 2 on \((1,2L/Q,1)\) and homogeneity. The \(Q=0\) case is an immediate flattening. This proves (2). Arithmetic implications are exact for the lower (bilinearization as below), and asymptotic tensor-power algorithms for each optimizing coordinate output map as usual.

The asymptotic rank of a tensor over a field does not change upon extending to its algebraic closure: one can take a decomposition of a finite tensor power over the closure, its coefficients lie in a finite extension, and powering that decomposition further and expanding the first two vectors in a basis while projecting the third coefficient onto a base-field component contributes only a fixed factor (the extension degree squared). Taking roots and the infimum over powers proves equality. See [Alman–Conner–Michałek–Vassilevska Williams, 2612.05793v1 §2.3](https://hexagonmath.org/pdf/2612.05793v1) for the same standard descent proof. Therefore all rank conclusions transfer to arbitrary base fields. Coordinate choices and upper padding are base-field linear maps.

## 3. A simultaneous almost-additive contact price

For Theorem B choose \(0<u<1/2\). We need a single spectral point with
\[
\theta_b=\theta=1-u^2,\qquad
\theta_a=\theta_c=\gamma=(1+u)/2.                                     \tag{7}
\]
In the contact tripod of the primary source these are obtained by placing the two endpoints of the \(\theta_b\) wire on equal unit arms and the opposite site on an arm of length \(u/(1-u)\): the price is \(2+t-t/(2t+1)=2(1+t)^2/(1+2t)\). Dividing the wire distances \(2,1+t,1+t\) by this price gives (7).

For arbitrary algebraically closed field, the equivalent direct deduction from the exact rectangular exponent avoids requiring a characteristic-specific contact tripod. Put \(k=1/(2u)>1\). The exact function on the interior nonflat neighborhood of \((1,k,1)\) is differentiable. Its value on the symmetric slice is \(1+k+1/(4k)\) by the named Corollary 2, so the middle derivative is \(1-1/(4k^2)=1-u^2\). The exterior derivatives agree by symmetry; by degree-one homogeneity their sum is
\[
(1+k+1/(4k))-k(1-1/(4k^2))=1+1/(2k)=1+u.
\]
The function is the support function of the compact matrix multiplication spectrum, so a maximizing spectral point exists at \((1,k,1)\). Differentiability implies every such maximizing weight vector equals the gradient, hence a single spectral point gives (7) on every square or rectangle. Indeed the supporting linear form has identical value and its directional slopes cannot exceed the derivative in either sign. This uses precisely the named all-field exact rectangular result, not a simultaneous maximizing assumption inferred from the square exponent alone.

At this point the simpler equal-exterior specialization of (5) for any rank-\(q\) output projection \(T_L\) of a \(d\)-square product gives
\[
\phi(T_L)\ \ge d^\theta q^\gamma.                                    \tag{8}
\]
The equality of the two outer weights matters: \(\sum s_i^{\gamma/\gamma}=q\). This estimate is stronger at \(q<d^2\) than merely multiplying the previous projection coverage bound \(q/d^2\) by the square value. It is useful specifically for the folded-output model.

## 4. Globally folded source with independent input blocks

Let \(q_l=\operatorname{rank} L_l\) (zero blocks may be discarded). The actual tensor of the common-output primitive \(S=\sum_l L_l(P_lQ_l)\) is a semidirect sum **sharing the output mode**, since distinct blocks have independent P and Q input banks. Each summand is isomorphic, after compression of its unused output coordinates, to a multiplication of arbitrary \(d_l\)-square inputs projected to a rank-\(q_l\) output map. This compression is made individually only to evaluate the summand, not on the common-output source. Therefore the same spectral point of (7) satisfies (8) on each summand, and a second application of Li Theorem 2.8, now with shared **output** mode and exponent \(\theta\) (the P-Q wire), yields
\[
\phi(S)^{1/\theta}\ge\sum_l \phi(T_l)^{1/\theta}
             \ge\sum_l d_l q_l^{\gamma/\theta}.                       \tag{9}
\]
This is the actual common-output tensor, not a direct sum of independent measurements; it makes no use of ordinary rank additivity. In particular arbitrary computations that fuse output decoding into the products and exploit long-inner multiplication across blocks are allowed.

For the factorized original-input reduction, write original entry coefficients as \(U^{(l)}_{ij}\), \(W^{(l)}_jX^{(l)}_k\) and the decoder as \(L_l(M)_o=\sum_{p,q}\Lambda^{(l)}_{o,pq} M_{pq}\). Consider the same physical-index matrix reshuffle of the complete coefficient tensor, row \((i,k,j)\), column \((o,j')\) for \(o=(i',k')\). In the desired ordinary multiplication it is an identity of dimension \(abc=Db\). The one-block contribution is
\[
H_l[(i,k,j),(o,j')]=\sum_{p,q,s,t} U^{(l)}_{ij}[p,s] X^{(l)}_k[t,q]
                                     W^{(l)}_{j'}[s,t]\Lambda^{(l)}_{o,pq}.
\]
As proved independently in the earlier full-block and partial-output structural theorem, the column-side vector space lies inside the tensor product of the output decoder span (dimension \(q_l\)) and the space spanned by the \(d_l^2\) vectors \(j'\mapsto W^{(l)}_{j'}[s,t]\) (dimension at most \(\min(b,d_l^2)\)). Hence its rank is at most \(q_l\min(b,d_l^2)\), regardless whether different blocks share the same output directions. Rank subadditivity proves
\[
Db\le\sum_l q_l\min(b,d_l^2),\qquad 1\le q_l\le d_l^2.                 \tag{10}
\]
This structural inequality is unconditional. It is valid also for a border realization: use generic ranks of the \(L_l\) over the coefficient field, note that the rank of the total reshuffle is at most the sum in (10), and specialize the regular total tensor. Vanishing minors remain zero even when individual terms have poles that cancel in the full sum. For parameter-dependent block primitives, their cost is that of the independent source over the coefficient field; all the named spectral inputs are applicable there after scalar extension.

Set \(p=\gamma/\theta=1/[2(1-u)]<1\), and \(\lambda=u/(1-u)=2p-1\in(0,1)\). For a single block abbreviate \(d=d_l,q=q_l\). Since \(q\le d^2\) and \(1-p>0\),
\[
q\min(b,d^2)
 =d q^p \frac{q^{1-p}}{d}\min(b,d^2)
 \le d q^p\ d^{-\lambda}\min(b,d^2)
 \le d q^p b^{1-\lambda/2}.                                         \tag{11}
\]
The last comparison follows termwise by splitting \(d^2\le b\) and \(d^2\ge b\). In the first range the power \(d^{2-\lambda}\) increases to \(b^{1-\lambda/2}\); in the second the power \(bd^{-\lambda}\) decreases from it. Combining (10), (11), and (9),
\[
\phi(S)\ge (D b^{\lambda/2})^\theta
        =D^{1-u^2} b^{u(1+u)/2}.
\]
This proves (3) by spectral duality, and the same lower holds for geometric border and exact tensor rank. For arbitrary base fields passage to the algebraic closure is valid as in §2. No finite-rank semidirect-sum additivity or degree-distribution assumption is used.

For formal scalar work, bilinearize at a generic base point, retaining the mixed coefficient of separate input increments. At most two new products of first-bank and second-bank linear forms arise per multiplication or division gate. In particular for division \(z=v/w\) the mixed coefficient is
\[
z_{PQ}=(v_{PQ}-z_0w_{PQ}-z_Pw_Q-z_Qw_P)/w_0.
\]
Thus work is at least half the actual rank of \(S\). Exact arithmetic claims are about that independent-input primitive, not a specially correlated computation of the already encoded original inputs.

For the critical shape \(\log D=2\log N\), \(\log b=(1/2+o(1))\log N\), so the exponent in (3) is
\[
2+\frac{u}{4}-\frac{7u^2}{4}.
\]
It is maximized over \(0<u<1/2\) at \(u=1/14\), giving exactly \(2+1/112\). More generally when \(2\log D\ge\log b>0\) and the stationary \(u=\log b/(4\log D-2\log b)\) is below \(1/2\), the logarithmic gain over \(\log D\) equals \((\log b)^2/[16(\log D-\log b/2)]\); in particular this holds throughout \(b\le\min(a,c)\) with \(b>1\).

If an ordinary \(N\)-by-\(K\)-by-\(N\) product is computed by coordinate boxes using separate such folded source calls, with every elementary product monomial covered, each box has exterior output count \(D_j\le N^2\) and width \(b_j\le K\). For any fixed \(u\),
\[
D_j^{1-u^2} b_j^{u(1+u)/2}
 =D_j b_j D_j^{-u^2} b_j^{u(1+u)/2-1}
 \ge D_j b_j N^{-2u^2} K^{u(1+u)/2-1}.
\]
Since \(\sum D_j b_j\ge N^2K\), total work is at least \(N^{2(1-u^2)} K^{u(1+u)/2}/2\). This covers unequal or overlapping coordinate boxes, not arbitrary oblique cross-box encodings. For K=\(\lfloor\sqrt N\rfloor\) it again gives (4).

## 5. Relation to the group-theoretic route

In the exact ITCS 2025 notation the representations map the group-ring input basis to \(\rho(x_i)\rho(y_j)^{-1}\) and \(\rho(y_j)\rho(z_k)^{-1}\), which are exactly the original factorized encoders. Each separating function is a linear combination of ordinary representation matrix entries. Therefore the entire vector of separator values on the product is of the form \(S((P_l),(Q_l))\) here, with shared outputs. The proof of the original reduction asserts correctness on the encoded inputs; the new bound concerns algorithms for this **same output map on independent representation inputs**, so it no longer assumes the representation products or even their measurement vectors are formed separately. For a finite group over a splitting field of nonmodular characteristic, the full Wedderburn transform allows arbitrary independent representation inputs. For arbitrary infinite-group finite-support restrictions or selected representations with correlated input images, their restricted domain may be smaller; no lower bound for such a correlated-domain-only primitive is asserted.

This theorem is complementary to the stronger exponent \(33/16\) for the narrower independent-output block model and the separate Plancherel-character finite-group result. It does not derive (4) by imposing the earlier independent-output requirement. Ordinary square or rectangular matrix multiplication complexity is unchanged.

## Reproduction

Run `bash replay.sh` (Python 3 only). The checks use complete finite-field coefficient tensors with genuinely common output coordinates, oblique projection torus pivots and exact row-type counts, integer rounded balanced/clamped projections, exact rational gradients of the named rectangular function, and integer-power arithmetic for the degree-moment inequality and optimized critical exponent. The two recent mathematical theorems and spectral duality are inputs to the proof, not conclusions obtained from the finite checks.
