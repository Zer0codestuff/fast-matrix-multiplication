# Additive lower bounds for matrix multiplication with free multiplication and division

## Abstract

We give a characteristic-independent lower bound on the number of binary additions and subtractions in **arbitrary formal rational** straight-line circuits for dense matrix multiplication, with multiplication and division free. Even with unrestricted intermediate degrees and poles, multiplying two n-by-n matrices needs at least

    4n² − 10n + 6

additions or subtractions. This improves the leading coefficient 2 in the unrestricted lower bound of Kirkpatrick–Kedem (1977), the strongest explicit equal-model numerical comparator located in our literature search. The proof uses formal logarithmic Hessians, which admit one symmetric rank-one source per addition, and a paired convolution Koszul minor. We also obtain a rectangular version and a quantitative transfer from additions to ordinary bilinear rank, valid in every characteristic. The latter gives a direct all-field proof of additive-only exponent equivalence; the equivalence in the real setting was already established by Lickteig (1990), and logarithmic jet transformations are classical in that work.

Separately, a cycle-surplus and adjoint conservation argument gives a joint bound for homogeneous quadratic circuits: if r nonscalar products are retained, then a >= r + 5n² − O((n²+r)/n) additions. Over GF(2), insertion of Shpilka's existing product lower gives (8−o(1))n² additions and (11−o(1))n² total operations, compared with published homogeneous bilinear bounds of (4−o(1))n² and (7−o(1))n² (Sergeev, 2025). The same graph argument covers full and modular polynomial multiplication. These homogeneous results use additional assumptions on the actual product operands; they must not be read as unrestricted additive bounds. We claim numerical additive lower bounds and explicit model transfers, not a new numerical value or lower bound for the matrix multiplication exponent.

## I. Unrestricted formal rational circuits

### 1. Formal Euler Hessian (all characteristics, arbitrary poles)

Let K be any field, let x=(x_1,...,x_p) be indeterminates, F=K(x). A formal rational straight-line circuit uses additions/subtractions, multiplications and divisions by any nonzero rational function, and field constants. Its outputs are rational functions, here the exact matrix product entries. We may omit identically zero intermediate values: any product with zero is zero, any addition with zero is a copy up to sign, and no division by identically zero is permitted. If a binary addition equals zero identically, omit that resulting zero value (possible in positive characteristic too). This never increases charged additions. Every remaining value f is a nonzero element of F.

Set D_i=x_i ∂/∂x_i, the commuting Euler derivations on F. Define the formal logarithmic gradient g(f)_i=(D_i f)/f and logarithmic Hessian H(f)_{ij}=D_i(g(f)_j). These are rational functions in every characteristic; no root, exponential, logarithm, characteristic-zero factorial, or function evaluation at a finite-field point is used. D_i commute; H is symmetric. Product and quotient rules give

    g(fg)=g(f)+g(g), H(fg)=H(f)+H(g);
    g(f/g)=g(f)-g(g), H(f/g)=H(f)-H(g).

Constants and single raw variables have H=0. For a nonzero h=f+g, write w=f/h, 1-w=g/h. Then g(h)=w g(f)+(1-w)g(g) and D_i w=w(1-w)(g(f)_i-g(g)_i). Consequently

    H(h)=w H(f)+(1-w) H(g)+w(1-w) v v^T,
    v=g(f)-g(g).                                                   (1)

For subtraction apply (1) to f+(-g); replacing g by -g leaves its logarithmic derivatives unchanged. This works even when characteristic 2 makes subtraction equal addition, and for p-th powers whose derivatives vanish. Therefore for a additions/subtractions, all output logarithmic Hessians simultaneously lie in the same F-linear span of at most a rank-one symmetric matrices v_i v_i^T (include zero sources in the count if needed). In tensor form, for outputs h_1,...,h_q,

    T_H=Σ_{j=1}^q e_j ⊗ H(h_j) belongs to F^q ⊗ F^p ⊗ F^p,
    T_H=Σ_{i=1}^{a} b_i ⊗ v_i ⊗ v_i.                              (2)

Thus any ordinary tensor-rank or rank-flattening lower bound for T_H over F is an unconditional additive-only lower for the original circuit. Products/divisions may be arbitrarily numerous. Intermediates may have arbitrary poles at points later used to specialize T_H; no representation or regularity of individual terms in (2) at such a point is assumed. The only specialization used below is directly on the known matrix of target H entries, all regular at that point.

### 2. Quantitative transfer to ordinary bilinear rank

Let h_j=x^T C_j y, j=1,...,q, be any finite family of nonzero bilinear forms over K in independent banks x,y. Let T=(C_j) be its ordinary bilinear tensor, and write bar K for an algebraic closure. Set D_x=diag(x), D_y=diag(y) (diagonal matrices, not derivative operators). The mixed x,y block of H(h_j) is

    H_xy(h_j) = D_x C_j D_y / h_j − g_x(h_j)g_y(h_j)^T.

Indeed D_{x_i}D_{y_k}h_j=x_i y_k (C_j)_{ik}, and the quotient rule subtracts the two logarithmic gradients. In particular this is a formal identity over K(x,y), also in characteristic two. Restrict the two tensor legs in (2) to x and y. Each source v_i v_i^T becomes one ordinary rank-one dyad. Multiply the slices by h_j and undo D_x and D_y, both invertible over K(x,y). The rank-one correction for each output contributes at most one more ordinary tensor summand. Thus

    R_{K(x,y)}(T) <= a+q.                                        (R)

Specialize the coefficients of this finite rational decomposition at a point in the algebraic closure outside the zeros of the finitely many denominator polynomials. Since every algebraic closure is infinite, such a point exists; the specialized tensor is still T. Hence R_{bar K}(T)<=a+q, and if K is infinite the same specialization can be done in K. Zero target output coordinates, if present, need not be counted in q. We make no fixed-size tensor-rank descent assertion for a finite base field.

**Consequence for exponents.** Define omega_+(K) as the infimum of exponents for the minimum number of binary +/− gates in formal rational n-by-n multiplication over K, with all products and divisions free. Define omega(K) using all scalar operations in ordinary division-free formal circuits. Certainly omega_+<=omega. For the other direction, a bound a(n)=O(n^tau) with tau>=2 gives, for each fixed n, a bilinear decomposition of size r<=a(n)+n² over bar K. Here tau>=2 follows also from the explicit lower below. The finitely many coefficients of this fixed decomposition lie in some finite-degree algebraic extension L/K. Block recursion on n^k-by-n^k matrices uses O(k max(r,n²)^k) ordinary L-operations (all linear maps of the fixed seed have finite scalar-operation counts). Padding to the next power n^k changes only a constant. Representing L in a fixed K-basis simulates every addition and multiplication by a fixed finite number of K-operations, using its multiplication table; it is enough to extract the base-coordinate outputs for K-inputs. No separability or perfectness assumption is needed on L/K. For each fixed n this multiplicative overhead is independent of k, not uniform in n, and no such uniformity is claimed. Thus omega(K)<=log_n(a(n)+n²), with arbitrarily small exponent slack. Taking arbitrarily large fixed n gives omega<=tau, and taking the infimum yields omega_+(K)=omega(K). This argument does not assert an efficient transformation of the given rational circuit at the same n; the coefficients of the rank decomposition may be expensive to discover.

This exponent equivalence is not a new discovery over the reals: Lickteig's 1990 work (as stated explicitly by Lickteig–Meer, 1997, §3, p.193) already established the real additive-only exponent identity by a logarithmic jet transfer (§2.4 of their paper). The direct coefficient-one mixed-Hessian inequality (R) is useful quantitatively and avoids characteristic-zero log/exp or Taylor factorials. We make no absolute priority claim for (R). The explicit paired Koszul argument below is a different numerical consequence; it does not follow merely from existence of an asymptotic exponent transfer.

### 3. Hessian of MM and a coefficient chart all fields

Let A=(A_{ik}), B=(B_{kj}) be independent n×n matrices. The target h_ij=Σ_k A_ik B_kj is a nonzero polynomial. For this output define probability-like weights

    w_{ij,k}=A_ik B_kj / h_ij,
    P_{ij}=diag(w_ij) - w_ij w_ij^T.                                 (3)

The raw variables are arranged in two banks, first by outer row i of A (each an n-vector of inner indices), second by outer column j of B (each likewise). Euler-log gradient of h_ij equals w_ij on A-row i and B-column j, zero elsewhere. Differentiating weights gives the identical block P_ij for BOTH within-row, within-column and crossed-row/column Hessian blocks at that row and column. More formally, H(h_ij) equals L_ij^T P_ij L_ij, with L_ij(a,b)_k=a_{ik}+b_{kj} on log-tangent coordinates. This follows by D_s w_k=w_k(δ_{sk}-w_s) in the appropriate row/column and zero elsewhere. No division by 2.

Now specialize target variables at the rank-one physical point A_ik=a_k for all i, B_kj=b_k for all j, with all a_k b_k nonzero and S=Σ a_k b_k nonzero. Choose these values in a scalar extension if necessary: a_k=1, b_k=1 for k<n, b_n=τ independent transcendental works in all fields. Then all h_ij=S, hence the target Hessian entries are regular. All P_ij equal one P=diag(w)-w w^T, with w_k=a_k b_k/S nonzero, Σw=1. Delete last inner log-tangent coordinate, so P' is the leading (n−1)×(n−1) principal matrix. It is nonsingular over any characteristic: diagonal D invertible, determinant lemma gives det(P')=∏_{k<n}w_k·(1−Σ_{k<n}w_k)=∏_{k=1}^n w_k !=0. The output Hessian at this specialization is exactly the symmetric tensor of bipartite signless edge vectors times this common inner covariance.

Let t=n−1. Also restrict each outer bank to its first t literal outer coordinates (last row A and last column B omitted in the log tangent). This is a fixed linear restriction of the n²+n² tangent coordinate space, leaving 2t² dimensions (t outer labels per bank times t inner tangent dimensions). No use of the output function at a zero raw coordinate is necessary; these are just tangent coordinates, and all specialized target raw variables may be nonzero.

For any t×t matrix D, extend D to an n×n output-weight matrix C with zero row and column sums by setting

    C_ij=D_ij (i,j<=t),  C_i,n=−Σ_{j<=t}D_ij,
    C_n,j=−Σ_{i<=t}D_ij, C_nn=Σ_{i,j<=t}D_ij.                      (4)

This works in EVERY characteristic, including characteristic dividing n (no normalization by n). Form the slice Σ_ij C_ij H(h_ij) and restrict both tangent legs as above. At the specialized point its pure A/A block is zero by zero row sums; its pure B/B block is zero by zero column sums. The two crossed blocks are the t×t top-left matrix D tensor P', and its transpose. Thus this slice is

    [ 0        D ⊗ P' ;
      D^T ⊗ P'      0 ].                                           (5)

This is a fixed linear output projection and fixed tangent restriction over K when D has coefficients in K. It does NOT rely on existence of a generic point of this rank-one specialization where all circuit gates are simultaneously defined. We only need regularity of the TARGET matrix entries from (3), which is guaranteed by S!=0.

**A border-rank consequence without output loss.** Retain all u outer row and w outer column coordinates of the mixed x,y Hessian for rectangular (u,v,w) multiplication. Specialize at the same rank-one physical charts, retaining v−1 inner tangent coordinates. The h_ij mixed blocks are now precisely E_ij tensor P', where E_ij is the u-by-w matrix unit and P' is the nonsingular (v−1)-square covariance above. This is equivalent by invertible linear maps to the usual multiplication tensor of format (u,v−1,w). The generic mixed tensor has ordinary rank <=a by (2). The specialization has geometric border rank <=a: indeed every polynomial vanishing on the Zariski closure of tensors of ordinary rank at most a over the algebraic closure pulls back along the length-a rank-one parameterization to a polynomial identity, and therefore vanishes also over the generic rational-function extension. It vanishes on the generic mixed tensor and hence also at this point, where all target entries are regular. This works over the algebraic closure, or after an auxiliary transcendental scalar extension (the resulting constant MM tensor satisfies the same defining polynomial identities over the algebraic closure). Consequently

    a >= geometric border rank of MM_(u,v−1,w).                   (B)

This does not specialize individual rank-one summands, and is not an ordinary-rank bound at the limiting chart. It is an alternative to (R) using no q-output correction.

### 4. Convolution exterior minor and the 4n² leading coefficient

Let Z have dimension 2t−1 with basis z_0,...,z_(2t−2), and choose slices D_k (k=0,...,2t−2) of size t×t with entries (D_k)_{ij}=1 iff i+j=k, zero otherwise (0-based indexing). Each is symmetric. By (4), choose their output weights C_k; this gives a projected target tensor in Z ⊗ V ⊗ V, V=K^{2t²} the tangent space. At the rank-one specialization this tensor has off-diagonal blocks D_k⊗P', both transpose-related, zero pure blocks.

For T in Z ⊗ V ⊗ V, use the standard Koszul flattening K_T: V^*⊗Λ^{t−1}Z -> V⊗Λ^t Z, sending a rank-one tensor z⊗u⊗v to the product of contraction by u, wedge multiplication by z, and insertion of v. Such a rank-one term has flattening matrix rank <= binom(2t−2,t−1)=δ. For any decomposition of length a the matrix rank is <=aδ, regardless of characteristic or symmetric restriction.

We recall and prove the particular square invertible convolution map:

    K_D: (K^t)^*⊗Λ^{t−1}Z -> K^t⊗Λ^t Z,
    K_D(e_j^*⊗η)=Σ_{i=0}^{t−1} e_i⊗(z_{i+j} wedge η).             (6)

For t=1 it is the one-dimensional identity. For general t this is the exact all-characteristic convolution-projection Koszul isomorphism: on X=P^{t−1}×P^{t−1}, take 2t−1 bilinear sections of O_X(1,1) given by coefficients of the product of two length-t polynomials. They have no common zero over ANY field extension, since a polynomial ring is a domain and the projective factors are nonzero. Their Koszul complex Λ^j Z^*⊗O_X(−j,−j) is exact (local contraction by a unit section). Twist by O_X(t,−1). For j<=t−2 the second factor O(−j−1) is acyclic; for j>=t+1 and <=2t−1 the first factor O(t−j) is acyclic. Only the two terms j=t and j=t−1 survive the ordinary line-bundle cohomology on projective spaces, both in cohomological degree t−1. At j=t, the factor H^{t−1}(O(0,−t−1)) has dimension t; at j=t−1 the factor H^{t−1}(O(1,−t)) has dimension t. Exact hypercohomology implies the sole differential between them is an isomorphism. Under Serre duality it is literally (6): multiplication by a coordinate on H^{t−1}(O(−t−1)) selects one coordinate by dual H^0(O(1)), multiplication by a coordinate on H^0(O(0)) inserts one coordinate, and the exterior contraction on Λ^j Z^* corresponds via the determinant duality to wedge multiplication on Λ^{(2t−1)-j} Z, up to a common harmless sign. All these standard cohomology identities hold in arbitrary characteristic. We use this standard Koszul-flattening framework without claiming novelty for the flattening or the convolution isomorphism itself.

Both off-diagonal sectors in (5) induce K_D tensor P' up to regrouping indices (D_k is symmetric and P' is nonsingular). Hence the full restricted-log-Hessian Koszul matrix is square invertible at this point, with rank

    2 t² binom(2t−1,t−1).                                           (7)

The target entries of this matrix are rational expressions regular at the specialized point over a scalar extension. Its determinant is therefore a NONZERO rational function over the original generic coefficient field. It follows that its rank is (7) over K(A,B) itself. This is a nonzero-minor argument, not specialization of the unknown summands of (2) or an unjustified assertion about ordinary rank under limits. If target point uses transcendental τ, a nonzero determinant there still certifies the original rational minor is not identically zero.

By (2) the matrix rank is <=a δ, giving

    a >= 2t² binom(2t−1,t−1)/binom(2t−2,t−1)
      = 2t(2t−1)
      = (4n−6)(n−1) = 4n²−10n+6.                                 (8)

**Theorem.** For n>=2, any formal arithmetic circuit over ANY field computing the full n×n matrix product must use at least 4n²−10n+6 binary additions/subtractions, even when ALL multiplications and divisions are FREE, regardless of intermediate degrees, origin regularity, or dependencies. The inequality is meaningful asymptotically; for the smallest sizes one can also use better known bounds. Arbitrary constants and unary scalings allowed free. No branching, bit-complexity, approximate-numerical-computation, or nonformal finite-field-function claim.

### 5. Rectangular version

Let A be u×v and B v×w; assume min(u,v,w)>=2. Set a=u−1, b=w−1, h=v−1, and WLOG a<=b by exchanging the two input banks and transposing the computation. The rank-one specialization and Euler Hessian formula of §§1 and 3 above apply verbatim: common inner covariance restricted to h coordinates invertible; restrict first a outer rows and first b outer columns; extend arbitrary a×b matrix D by the last row/column so output weights have zero row and column sums. The two diagonal pure-input blocks vanish; crossed blocks D tensor P', D^T tensor P'. Choose Z of dimension q=a+b−1 and D_l the projected convolution slices δ_{i+j,l}, 0<=i<a,0<=j<b. Put s=a−1, δ=binom(q−1,s).

The square convolution-projection Koszul isomorphism in rectangular dimensions is proved by the same no-common-zero Koszul complex on P^{a−1}×P^{b−1}, twisted by O(b,−1), as in §4: only j=b,b−1 survive, both in cohomological degree b−1, and their dimensions after taking exterior factors agree. At degree s=a−1, its D-sector is an isomorphism of source size b*binom(q,s) and target size a*binom(q,s+1), since binom(q,s+1)/binom(q,s)=b/a. The opposite D^T-sector has a-dimensional input, b-dimensional output. Its Koszul map is square invertible at degree b−1 by exchanging the dimensions, and therefore INJECTIVE at the smaller degree s=a−1. Proof of downward injectivity: if η in V^*⊗Λ^p Z is in kernel at p<s0, wedge each exterior component with arbitrary ξ∈Λ^(s0−p)Z; the resulting vector is in kernel at s0 by the exterior differential formula. Injectivity there forces η∧ξ=0 for all ξ; the wedge pairing into Λ^s0 Z separates each nonzero exterior vector since s0<=q, hence η=0. This needs no characteristic assumption. In particular at p=s the opposite sector has rank a*binom(q,s).

Together the blocks give rank h(a+b)binom(q,s) of the restricted Hessian Koszul flattening. Each addition contributes rank <=δ. The nonzero minor at the specialization implies generic rank at least this large over the original rational function field, same reasoning as square. Thus

    a_add >= ceil[ h(a+b)(a+b−1) / b ]
          = ceil[(v−1)(u+w−2)(u+w−3) / max(u−1,w−1)].

Symmetric formula by choosing s=min(u−1,w−1)−1. When u=w=n and v=n this equals (4n−6)(n−1), as in the square theorem. Kirkpatrick–Kedem 1977 primary result A6 gives (u+w−1)(v−1), so for growing balanced outer dimensions the asymptotic improvement factor is 1+min(u,w)/max(u,w); very unbalanced sizes may have only a modest gain or require the old bound instead. No new rank/exponent. Purely rectangular specialization, all arbitrary rational circuits, all fields, products/divisions free.

Within this specific convolution projection, applying a middle wedge degree p between a−1,b−1 cannot improve the flattening ratio, because one block surjective and opposite injective give total a[binom(q,p)+binom(q,p+1)]*h and the ratio to binom(q−1,p) is a*q*(q+1)/[(p+1)(q−p)]*h, maximized at interval endpoints. Not a global impossibility for other tensors/flattenings.

### 6. Comparisons in the unrestricted model

The explicit strongest equal-model numerical lower located is D. G. Kirkpatrick and Z. M. Kedem, *Addition Requirements for Rational Functions*, SIAM J. Comput. 6(1), 188–199 (1977), [DOI 10.1137/0206015](https://doi.org/10.1137/0206015), also [Cornell technical report](https://hdl.handle.net/1813/7322). Their published §6 result A6, p.198, gives (u+w−1)(v−1) additions/subtractions for multiplication of u-by-v and v-by-w matrices, in particular 2n²−3n+1 for squares. The paired exterior minor in §4 above improves this coefficient 2 to 4, with no restrictions on intermediate degrees, use of arbitrary coefficients, reuse of gates, or poles. For small n, taking the maximum with the older bound is appropriate.

The earlier logarithmic-transfer and asymptotic equivalence of addition and multiplication exponents must be credited to T. Lickteig, *On semi-algebraic decision complexity*, Habilitationsschrift, Universität Tübingen and ICSI Berkeley report TR-90-052 (1990), explicitly reported by T. Lickteig and K. Meer, *Semi-algebraic complexity—additive complexity of diagonalization of quadratic forms*, Revista Matemática de la Universidad Complutense de Madrid 10 (1997), supplement, §§2.4 and 3, [DOI 10.5209/rev_REMA.1997.v10.17360](https://doi.org/10.5209/rev_REMA.1997.v10.17360). The latter gives a logarithmic/exp jet transfer on p.190, and states exponent equivalence on p.193. See also their subsequent *Semi-algebraic Complexity—Additive Complexity of Matrix Computational Tasks*, J. Complexity 13 (1997), 83–107. The present formal Euler Hessian proof works in arbitrary characteristic and produces the explicit finite bound; it is not a claim that the use of logarithms, derivative transfers, or the real exponent equivalence is new. We have not proved absolute bibliographic priority: the complete 1990 report and the original full 1981 Pan paper (DOI [10.1016/0020-0190(81)90035-1](https://doi.org/10.1016/0020-0190(81)90035-1)) were not available for detailed checking. Pan’s 1983 [DOI 10.1016/0196-6774(83)90031-7](https://doi.org/10.1016/0196-6774(83)90031-7) expressly treats linear and bilinear algorithms. We do not infer an unseen result’s scope from its title.

Homogeneous bilinear addition complexity has different hypotheses and can have stronger explicit lower bounds. Probert's 1976 [DOI 10.1137/0205016](https://doi.org/10.1137/0205016) treats bilinear algorithms; his bound 4n²−4 for bilinear chains is noted in A. O. Slisenko, *Complexity problems in computational theory*, §2.1, p.103. Sergeev's 2025 lower also concerns bilinear circuits. Neither is an equal-model unrestricted rational lower. Part II establishes a stronger result in the homogeneous model separately.

**Preprint guard.** The 24 November 2026 manuscript [*The matrix multiplication exponent is nine fourths*](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026) claims an all-field numerical exponent and a superquadratic geometric border-rank lower. No part of our proof relies on its validity or formalization. If its claimed border-rank lower n^(9/4) is established, (R) would imply a>=n^(9/4)−n² and (B), by restricting its rectangular tensor to an (n−1)-square cube, would imply the stronger large-n CONDITIONAL lower a>=(n−1)^(9/4). The explicit 4n²−10n+6 theorem and the homogeneous results here are unconditional; they are not claims of a new superquadratic rank, exponent, or arithmetic lower. We also do not compare formal polynomial identities to Boolean circuits that need agree only on finite-field input points.

## II. Homogeneous quadratic circuits: cycle surplus and adjoint separation

### 7. Models, distances and the main theorem

Let K be a field. We use formal polynomial identities, not merely agreement on the finite set of field inputs. The homogeneous quadratic model computes a vector-valued homogeneous quadratic map F:K^p -> K^q. Binary linear gates compute a weighted sum of two previous values; charge one addition, with all scalar coefficients, copying and unary scalar operations free. Constants and affine unary shifts can be forgotten when projecting to degrees 1 and 2. Every retained nonscalar product has TWO homogeneous linear forms of the original p variables as its actual operands. The graph need not be layered: linear gates may mix raw linear values and quadratic products, and actual product operands can be recovered by cancellation of dependent quadratics. Bilinear circuits are the special case where the two operands belong to opposite input banks. There is no native decomposition, bounded coefficient or fanout restriction. Remove zero products and structurally dead fragments, and count the r retained useful products and a additions (redundant padding with unused product gates is not part of the tradeoff). All p physical inputs and q outputs in the applications are essential/nonzero.

Consider the linear network obtained by cutting each product gate into two argument sinks and a new independent formal product source, as described in §8. Forward raw argument forms have a linear encoding map; the adjoint of the product-source-to-output block gives a linear decoding-dual map. Assume:

* For every nonzero raw vector supported on a fixed literal coordinate subset I of size p', at least d_in of the 2r argument-slot values are nonzero.
* For every nonzero physical output covector supported on a fixed literal subset J of size q', its formal-product-source coefficients are nonzero at at least d_out slots.

These properties concern ordinary Hamming support, counted with source/terminal multiplicity. We do not assume any independence of actual product polynomials. Put d=min(d_in,d_out) and L=floor(d/2)>=1.

**Theorem H (coordinate-truncated distance bound).** Every such circuit satisfies

    (1+3/L)a >= p+r+p'+q' - 2r/d_in - r/d_out
                    -(p-p')-(q-q') -(p+5r+2q)/L.                 (H1)

In particular, for I,J the full coordinate sets,

    (1+3/L)a >= 2p+q+r - 2r/d_in - r/d_out -(p+5r+2q)/L.         (H2)

If p+q is of order M, the loss p-p'+q-q' is o(M), and both distances tend to infinity, then for costs r=O(M) this gives a>=r+2p+q-o(M). The explicit bound applies also when r grows faster; the asymptotic error is O((p+q+r)/d)+O(p-p'+q-q'). Since its coefficient of r after dividing is positive for sufficiently large d, one may substitute any valid multiplicative lower bound r_0 of order M even when r itself is larger.

### Why a different method is needed

The trivial output connection count a>=r-q and the direct-sum reduced complexity method capture only part of the cost. The crucial new step here is to count the raw-input and output-adjoint requirements ADDITIVELY across the SAME graph cuts. Their path signals satisfy a local conservation identity, because the raw-to-output block vanishes identically; this gives orthogonality instead of charging a cut edge twice. None of the following proof relies on independence of different product signals, a pure three-stage implementation, or bounds on gate coefficients.

### 8. Linear fragment graph and cycle surplus

Cut every product gate, detaching its two arguments into terminal leaves and treating its output as a new independent formal source. The raw p variables and the r formal source variables now feed a purely linear DAG, whose terminal leaves are the 2r argument slots plus the q physical outputs. Coefficients in this lifted network need NOT have zero product-source contributions toward the argument forms: the actual dependent quadratics may cancel. However setting all formal product-source variables to zero gives the actual homogeneous linear part at every vertex, and thus gives the true argument forms and identically zero at the physical output leaves. The actual physical output quadratic part is obtained by assigning the actual product polynomials to the formal product sources.

Suppress all scalar unary gates, including constant-only wires and affine shifts after forgetting degree-zero values; they do not carry homogeneous degree 1 or 2. This does not increase binary addition count. Prune dead branches and zero product gates. Retain at most a binary two-input linear gates, say a0; drop a unary/zero gate if appropriate, retain parallel edges if the same predecessor is used twice. Give each live argument and output its own terminal leaf even if it is merely a copy. Every component has a raw or formal-product source, since the graph is a DAG and any component without these contributes zero. A useful component without raw sources cannot provide a nonzero homogeneous linear operand (the raw projection there is zero); it must contain an output leaf. Charge components with exceptional raw or output coordinates to the numbers p-p' and q-q'. For each remaining component with a retained raw coordinate, test that raw unit direction: at least d_in nonzero argument slots all lie within the component. A remaining component without raw coordinates but with a retained output leaf has at least d_out formal product source slots, by testing that output covector. Thus the number of connected components satisfies

    c <= 2r/d_in + r/d_out + (p-p') + (q-q').                     (H3)

Before splitting fanouts the undirected multigraph has p+r+a0+2r+q vertices and 2a0+2r+q edges. Hence its feedback-edge count (cycle rank) is

    e = |E|-|V|+c = a0-(p+r)+c.                                   (H4)

Expand a vertex with t>=2 output edges into a rooted binary tree using at most t-1 free COPY vertices (with one incoming and two outgoing arcs, all local weights 1 except original coefficients at the original targets). Preserve all input and terminal vertices; root gate fanout at most 1. This preserves e, c and DAG computation, and leaves max undirected degree <=3. Its vertex count N <= p+5r+3a0+2q, since there are at most the initial number of edges worth of added COPY vertices. Unary scalar weights can be carried on edges. Nothing about memory or layout is assumed.

Take any spanning forest; delete its e nonforest edges. Root each tree at a leaf so each node has <=2 children. Greedily group bottom-up: each child returns a not-yet-grouped connected remainder of size <L; combine these with the parent. Whenever the resulting size is >=L, finalize a cluster and sever its parent edge if any. Such a cluster has size <=2L-1<d. Final root remainders also satisfy the size bound. At most N/L parent edges are severed because every finalized cluster contains >=L disjoint vertices. Use the resulting partition of ALL vertices, but restore ALL the original edges when forming the cross-cluster edge set K_cut. Edges deleted from the forest may have both endpoints in one cluster, so

    |K_cut| <= e + N/L.                                            (H5)

Each cluster has fewer than both d_in argument leaves and d_out formal-product source vertices. Internal original nonforest edges need not be deleted; that cluster's subnetwork is still a DAG. No multiplicity issue for parallel edges.

### 9. Two cut-image spaces are simultaneously injective

For a raw input vector u supported in I, set all formal product sources to zero, run the lifted linear DAG, and record x_e = forward value at the TAIL of each cross-cluster edge e. (Edge weights are accounted for separately, so a zero x_e delivers zero.) This gives a linear map X:K^I -> K^{K_cut}. It is injective. Indeed, if all cross-edge values vanish, each cluster evaluates in isolation with exactly its own raw coordinates. If any nonzero raw coordinate vector occurred in one cluster, set all raw inputs in other clusters to zero. This single-cluster supported vector produces exactly the same internal computation and zero elsewhere: the original cluster computation has zero on its outgoing cut edges, and this proposed global evaluation satisfies all DAG equations, hence is the unique evaluation. Its argument support lies entirely in that cluster, whose argument count is <d_in, contradiction. Thus u=0. Literal coordinate selection I ensures the isolated vector still satisfies the distance hypothesis; a general linear subspace might not be preserved by this operation.

Use the reverse linear DAG with output-covector seeds v supported in J on the physical output leaves and zeros as seeds on argument leaves. At every vertex i write y_i for the standard reverse-mode adjoint, i.e. seed_i + sum of weighted adjoints of children. Record for crossing e=(i,j) the *weighted* reverse value Y_e=w_e y_j, where w_e is the edge coefficient. The cut map Y:K^J -> K^{K_cut} is injective by the precisely analogous isolated-cluster argument in the reverse DAG: with zero reverse cut values a nonzero output covector supported in one cluster would induce formal-product-source coefficients supported only on that cluster, fewer than d_out. All of these statements are strictly linear; no relation among actual product polynomials is needed.

### 10. Local conservation, orthogonality, and the bound

For any forward run and reverse run just defined, the forward values satisfy x_j = src_j + sum_{e=(i,j)} w_e x_i, with src nonzero only at raw source vertices. The reverse values satisfy y_i = seed_i + sum_{e=(i,j)} w_e y_j, with seed nonzero only at physical output terminal leaves. At any vertex i, the difference between outgoing and incoming edge pairings is therefore

    sum_out x_tail w_e y_head - sum_in x_tail w_e y_head
      = src_i*y_i - x_i*seed_i = 0.                                (H6)

Last equality: the raw-to-output matrix of the lifted DAG is identically zero, so forward physical outputs vanish and reverse adjoints on raw sources vanish. Formal-product sources have src=0; argument terminal leaves have seed=0. This computation permits arbitrary shared fanout and interleaving. Every edge pairing is the literal product of the recorded forward and reverse signals.

Sum this identity within each cluster, cancelling internal edges, then multiply by a distinct scalar lambda_C for each cluster and sum over clusters. The result is

    sum_{e in K_cut} (lambda_tail_cluster-lambda_head_cluster) X_e(u) Y_e(v) = 0

for every u,v. Work in a rational-function scalar extension if the original field is too small to contain distinct lambda_C; dimensions of X,Y are preserved by extension and the diagonal form is now invertible, in any characteristic. Importantly the distance assumptions need only hold over K; the cut maps are already injective over K, and only their ranks are extended. Thus im(X) and im(Y) are orthogonal under a nondegenerate pairing on K^{K_cut}, and injectivity gives |K_cut|>=p'+q'. In combination with (H3)–(H5),

    a0 >= (p+r)-c + e >= p+r+p'+q'-c-N/L.

Insert N<=p+5r+3a0+2q and (H3), replace a0 by the larger original a on the left. This proves Theorem H.

The zero raw-output cross block matters: on a single nonzero wire from one raw source to one output, the forward and reverse cut images are both one-dimensional but the cut has only one edge. The cluster-supported coordinate condition also matters: a repetition-code line is mapped by the identity DAG to d independent argument components with distance d, without needing any cross edges. Neither example satisfies the respective crucial hypothesis of Theorem H.

### 11. Matrix multiplication over arbitrary fields

Let F(A,B)=AB for n by n matrices. Then p=2m,q=m,m=n². For every nonzero pair direction (A,B), the derivative (X,Y)->XB+AY has rank >=n: use X=0 if A!=0, or Y=0 if B!=0. In homogeneous quadratic circuits the derivative of each product L M is L(z) M(.) + M(z) L(.); each nonzero argument-slot value contributes one rank-one map after decoding. Hence d_in=n. For a nonzero output covector C, the mixed (A,B) coefficient matrix H of trace(C^T AB) has rank n*rank(C)>=n. Polarize the scalar homogeneous quadratic by Q(u+v)-Q(u)-Q(v). Its polar matrix is [0,H;H^T,0], rank 2n*rank(C). Each product of any two linear forms has polar matrix of rank <=2 (no division by 2 is required, including characteristic two). Consequently d_out=n for BOTH quadratic and bilinear circuits. This works over every field and with arbitrary signs and dependent products. For either family the explicit finite bound is

    (1+3/floor(n/2)) a >= 5m+r-3r/n-(4m+5r)/floor(n/2).            (H7)

Equivalently a>=r+5m-O((m+r)/n). Over GF(2), Shpilka's ordinary bilinear and quadratic multiplicative bound r>=3m-o(m) gives a>=8m-o(m), total a+r>=11m-o(m). Over arbitrary field, the bilinear rank lower r>=2.5m-3n of Blaser gives a>=7.5m-o(m), total>=10m-o(m). These are valid absolute corollaries even if the actual product count is much larger. Every other matched multiplicative lower can be inserted directly (H7); we do not claim a new or optimal multiplicative bound. In particular we use Blaser's 2.5m bound only for bilinear absolute corollaries here, not as an unverified assertion about arbitrary quadratic models. Conversely the GF(2) 3m lower is available in both models. Scalar operations were free, so charging them cannot weaken the lower.

For rectangular format (u,v,w), p=uv+vw, q=uw. The one-sided derivative ranks are >=min(u,w), and output polar rank >=2v, giving d_in=min(u,w), d_out=v. Without discarded coordinates, (H2) proves

    a >= r+2uv+2vw+uw - O((uv+vw+uw+r)/min(u,v,w))

as min(u,v,w)->infinity, uniformly over fields. This is a joint rank-addition tradeoff, consistent with Probert transposition (swapping input/output rectangle changes addition cost by the corresponding dimension difference).

### 12. Full and modular polynomial multiplication

#### 12.1 Product of two length-n polynomials (full convolution)

Input x,y in K^n represent polynomials of degree <=n-1, full product has 2n-1 coefficients. p=2n, q=2n-1. In any nonzero direction (x,y), the derivative has rank >=n since multiplication by a nonzero polynomial is injective on the other n-dimensional input space. Thus d_in=n. Put h=floor(sqrt(n)), and retain output indices J={h,h+1,...,2n-2-h} (for n large). For nonzero covector c supported on J, let k be its first nonzero coefficient. The n×n mixed coefficient matrix is H_{i,j}=c_{i+j}. If k<=n-1, its top-left (k+1)×(k+1) submatrix has entries zero at i+j<k and c_k on the anti-diagonal, hence is invertible. Rank >=k+1>=h+1. If k>=n, let l be its last nonzero index; its bottom-right square of size 2n-1-l has c_l on the anti-diagonal and zero at i+j>l, hence rank >=2n-1-l>=h+1. Thus polar rank >=2(h+1); d_out=h+1. Only 2h coordinates discarded. This is formal in all characteristic.

Formula (H1), and r>=2n-1 by independent physical output coefficients, gives a>=8n-o(n) and total >=10n-o(n), in both homogeneous quadratic and bilinear models over every field. More specifically a>=r+6n-O(sqrt(n)+(r+n)/sqrt(n)); no assumption on optimum r is needed. The all-field lower alone exceeds the 5n-o(n) GF(2) bilinear additive lower of Sergeev (2025 Corollary 5). For example, the Brown–Dobkin 3.52n-o(n) binary bilinear multiplicative lower (IEEE Trans. Comput. 29 (1980), 337–340, DOI [10.1109/TC.1980.1675583](https://doi.org/10.1109/TC.1980.1675583), cited and substituted in Sergeev’s Corollary 5) gives at least (9.52-o(1))n additions and (13.04-o(1))n total for that bilinear model. The universal 8n/10n bounds above need no such input. Stronger pre-existing product lower bounds are insertable with their own model hypotheses.

#### 12.2 Multiplication modulo any monic polynomial in the fixed power basis

For monic f in K[z] of degree n, write R=K[z]/(f); inputs, outputs in the power basis of dimension n. For a nonzero element x of degree <n-h, the rank of multiplication by x is n-deg gcd(f,x)>=h+1. Indeed, writing f=d f', x=d x' with d=gcd, kernel consists exactly of multiples of f' modulo f. This includes repeated f roots and arbitrary characteristic. Retain the first n-h physical input coordinates on each bank. Then d_in>=h+1 by one-sided derivative.

To obtain an output coordinate condition without changing basis, let ell(r)=[z^{n-1}]r in the quotient power basis. The matrix G_{i,j}=ell(z^{i+j}) is zero when i+j<n-1 and equals 1 when i+j=n-1, hence nonsingular by anti-triangularity, regardless of high-index entries. The identification a↦c with c_i=ell(a z^i) is an isomorphism from R to the output dual. If deg(a)<n-h, then for every i<h the product a z^i has degree <=n-2, so c_i=0. The degree-<n-h subspace has dimension n-h, so its image is EXACTLY the coordinate covector subspace supported on J={h,h+1,...,n-1}. For such a,c the matrix of c^T(xy)=ell(a x y) is G composed with multiplication by a; its rank is n-deg gcd(f,a)>=h+1. Polarization gives d_out>=h+1. This discards h input coordinates per bank, h output coordinates. Take h=floor(sqrt(n)). Formula (H1), p=2n,q=n, yields

    a>=r+5n-O(sqrt(n)+(r+n)/sqrt(n)).

By output conciseness r>=n, hence a>=6n-o(n), total>=7n-o(n), all fields, both models. This applies to cyclic convolution (f=z^n-1), including characteristic dividing n, and improves its published GF(2) 4n-o(n) additive lower (Sergeev, Corollary 5). It also applies to truncated polynomials f=z^n and arbitrary monic quotient rings in the fixed power basis. We have not changed any physical basis. (For cyclic convolution another literal identification uses c(z^{-1}) and the constant coefficient functional, whose pairing is a permutation matrix.)

#### 12.3 Multiplication in a finite-dimensional division algebra

Let D be a division algebra of dimension n over its central coefficient field K and fix ANY K-basis (commutativity unnecessary). Nonzero left and right multiplication are invertible, so derivative rank >=n and d_in=n; for nonzero linear functional C each nonzero x admits y=x^{-1}z with C(z)!=0, so the scalar bilinear pairing is nonsingular, polar rank 2n, d_out=n. Consequently a>=r+5n-O((r+n)/n) for arbitrary fields/bases. Over a finite extension field D/K the min distance need not hold over an algebraic closure, but (H1) used the original-field distance and only extended the already injective linear cut maps for distinct cluster weights. No scalar extension of the division property is assumed.

### 13. Published homogeneous comparisons


The main matched comparison is I. S. Sergeev, Math. Notes 118(4), 848–862 (2025), DOI [10.4213/mzm14541](https://doi.org/10.4213/mzm14541) (English DOI [10.1134/S0001434625605143](https://doi.org/10.1134/S0001434625605143)). His §3 Lemma 2 and §6 Corollary 3 give (4-o(1))n² additions and (7-o(1))n² total in GF(2) bilinear algorithms; his footnote 11 permits mixing linear and product values in addition gates. §6 Corollary 5 gives (5-o(1))n additions for full length-n polynomial multiplication, (4-o(1))n for cyclic convolution, (8.52-o(1))n total for full multiplication. The proof uses a one-matrix specialization and reduced linear circuit complexity. Its auxiliary complexity is bounded by twice the row dimension plus the column dimension; the particular specialization estimate for square MM therefore does not exceed 4n². The homogeneous lower bounds here are for the same homogeneous bilinear model over GF(2), also allowing arbitrary fields and homogeneous quadratic operands. No direct comparison with a restricted no-reuse, bounded-depth, or bounded-coefficient model is intended.

Other primary literature and context:

* A. Shpilka, *Lower Bounds for Matrix Product*, SIAM J. Comput. 32(5) (2003), [10.1137/S0097539702405954](https://doi.org/10.1137/S0097539702405954), [arXiv:cs/0201001](https://arxiv.org/abs/cs/0201001), Theorems 1–2: 3n²-o(n²) binary products even in the homogeneous quadratic model. The rank-metric code is due to the prior multiplicative work; the present new step concerns the paired boundary cut spaces of the additive circuit, not a new product lower.
* M. Blaser, *Beyond the Alder–Strassen bound*, Theor. Comput. Sci. 331 (2005), [10.1016/j.tcs.2004.09.029](https://doi.org/10.1016/j.tcs.2004.09.029). We use the valid all-field 2.5n²-3n lower conservatively as a bilinear rank lower; this is not a claim that no stronger product bound is available for particular fields. Equation (H7) permits direct substitution of any further valid bound.
* R. L. Probert, *On the Additive Complexity of Matrix Multiplication*, SIAM J. Comput. 5 (1976), [10.1137/0205016](https://doi.org/10.1137/0205016); also his Waterloo report [*On the Complexity of Matrix Multiplication* (1973)](https://cs.uwaterloo.ca/research/tr/1973/CS-73-27.pdf), which explicitly records Kirkpatrick’s unrestricted 2n²−3n+1 lower at p.133, Eq. (2): graph representation and additive transposition. We do not claim novelty for a graph model or transposition itself. N. H. Bshouty, *On the additive complexity of 2×2 matrix multiplication*, [10.1016/0020-0190(95)00176-X](https://doi.org/10.1016/0020-0190(95)00176-X): exact 15 additions under rank-seven in every field, a different small-size result.
* *On the Reuse of Additions in Matrix Multiplication*, [10.1137/S0097539793251761](https://doi.org/10.1137/S0097539793251761): strong lower bounds under reuse restrictions. Ran Raz, *On the Complexity of Matrix Product*, [10.1137/S0097539702402147](https://doi.org/10.1137/S0097539702402147): superlinear lower for bounded-coefficient arithmetic circuits. Our result permits arbitrary coefficients, unrestricted reuse and depth, and is not a claim to improve restricted superlinear lower bounds.
* A. Gal, K. A. Hansen, M. Koucky, P. Pudlak, E. Viola, *Tight bounds on computing error-correcting codes by bounded-depth circuits with arbitrary gates*, [ECCC TR11-150](https://eccc.weizmann.ac.il/report/2011/150/): good-code encoding wire complexity vs depth. Here the exact algebraic rank-distance conditions are used in both forward and reverse directions in one graph with a zero cross block, and cost is arithmetic addition gates without a depth restriction.

## III. Total operation implications of the unrestricted theorem

### 14. Separate quadratic-jet transfer

For completeness the unrestricted additive lower can be combined with a matched **multiplicative** lower. Let an arbitrary formal rational circuit compute the exact dense product, and let r count its nonscalar product/division gates. At any base point where the circuit is regular, project each wire to its Taylor terms (f_0, ell_f, Q_f) of degrees 0,1,2. For multiplication and division respectively the exact formal quadratic recurrences are

    Q_(fg)  = g_0 Q_f + f_0 Q_g + ell_f ell_g,
    Q_(f/g) = Q_f/g_0 − f_0 Q_g/g_0²
                  − (ell_g/g_0²)(ell_f − (f_0/g_0)ell_g).

Here ell denotes the linear Taylor term and g_0!=0 at a division. Each original nonscalar multiplication or division contributes at most one product of homogeneous linear forms; addition/subtraction contributes no quadratic source. Division with a constant numerator and nonconstant denominator is nonlinear and counted, with source f_0 ell_g²/g_0³. The output quadratic term therefore has a homogeneous quadratic decomposition of length <=r, over the coefficient field of the chosen base point. The target MM quadratic term is the same at every base point. No division by 2 is required, including in characteristic two. For general rational circuits choose the generic point over K(t_1,...,t_(2n²)), so all denominators are nonzero. For division-free or origin-regular circuits we can choose the origin over K itself. Crucially, a bound specific to the original finite field must not be applied after extending that field to handle poles.

Together with the unrestricted addition bound of §4, the known homogeneous quadratic bound of at least 3n²−o(n²) over GF(2) (Shpilka, cited below) gives at least 7n²−o(n²) total operations for arbitrary-degree formal division-free or origin-regular circuits over GF(2). Using instead the all-field quadratic lower 2n²+n−3 of Bläser (as reported in §1.1 of Shpilka's *Lower Bounds for Matrix Product*, reference [2] there, Bläser, Computational Complexity 8 (1999), [DOI 10.1007/S000370050028](https://doi.org/10.1007/S000370050028)) over the generic coefficient extension yields 6n²−O(n) total in the unrestricted rational model. No new multiplicative lower is proved here. The homogeneous 11n² leading coefficient in §11 is conditional on the extra operand restrictions of §7, not a consequence of this Taylor extraction for arbitrary circuits.

## IV. Verification and limitations

The included exact replays cover the formal Euler Hessian identities and paired convolution minor, graph cut/conservation identities (including dependent products and shared mixed linear nodes), literal quotient-coordinate distances, and Taylor product/division sources. They are small finite regression checks, not substitutes for the all-characteristic symbolic proofs. Counts refer to scalar gates, not bit complexity, memory accesses, or physical runtime; formal rational algorithms permit poles at particular inputs so long as no denominator is identically zero in the rational function field. No bounded-coefficient, bounded-depth, low-fanout, or native decomposition assumption is made in Part I. Part II has the expressly different homogeneous operand hypothesis.
