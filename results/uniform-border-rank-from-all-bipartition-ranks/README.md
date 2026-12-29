# Uniform border rank from all bipartition ranks: a bounded commuting-core theorem

**Theorem; exact tensor algebra only.** Let K be an algebraically closed field, of arbitrary characteristic. For a nonzero order-k tensor T define r to be the maximum rank of all its two-block matrix flattenings, including the trivial cuts. Then

\[
 \underline R_K(T)\le B(r):=r^{3r-3}\,r\binom{r^2+r-1}{r-1}.
\]

The bound is independent of k and every local dimension. Moreover T is the leading coefficient of a polynomial sum of at most B(r) products of local vectors, at order at most r−1. For the ordinary rank over K, R_K(T)≤(k+r)B(r). Consequently fixed maximum cut rank forces bounded geometric border rank and at most linear ordinary-rank growth in the arity. These conclusions hold for geometric border rank of tensors over arbitrary fields by extension to their algebraic closures. No real-topological border-rank bound over a non-algebraically-closed field is asserted.

The mechanism is a stronger structural result: after compressing trivial local dimensions, there are at most 2r−2 anchor sites and at most r−1 further exceptional sites. Every remaining site's linear matrix bank can be represented on one common r-dimensional space, simultaneously commuting with every other remaining bank (including within each bank), in a single factorization of T. The exceptional banks commute with all distinct-site banks but need not commute internally. No translation invariance, genericity, positivity, approximation, or regularity hypotheses are used.

## Prior-art gate and precise open question

Florido-Llinàs, Alhambra, Trivedi, Schuch, Pérez-García and Cirac, *The product structure of MPS-under-permutations*, PRX Quantum **6**, 040338 (2025), DOI [10.1103/8sbs-t24w](https://doi.org/10.1103/8sbs-t24w), [arXiv:2410.19541v2](https://arxiv.org/abs/2410.19541), §IX asks whether the broader MPS-under-permutations property can coexist with border rank growing with the number of factors, after proving structured cases; the paper distinguishes exact bounded all-cut ranks from approximate versions. For the exact all-cut-rank setting, the answer is no, over C and geometrically in every characteristic. Approximate all-cut promises and norm-dependent quantitative questions remain open here.

Yifeng Li, [*Mean cut entropy, approximate tensor rank, and the cost of product-unitary decompositions*, Hexagon 2612.09520v1](https://hexagonmath.org/pdf/2612.09520v1), p.4 (Dec 2026), explicitly restates that question and gives an approximation bound depending on accuracy and site count, not a uniform exact geometric border-rank bound. Draisma–Kuttler [arXiv:1103.5336](https://arxiv.org/pdf/1103.5336), Thms.1.2/2.1, Prop.4.2 and §5, establish bounded-degree descriptions of a specified border-rank locus and equivariant Noetherianity of flattening loci; those concern fixed threshold equations and contractions, not the uniform upper rank bound proved here. The exact all-cut rank≤2 case is classical (Landsberg–Manivel/Raicu), and Odagiri's [Hexagon 2612.08196v2](https://hexagonmath.org/pdf/2612.08196v2) (Dec26) classifies ordinary ranks at that threshold. The present theorem treats arbitrary thresholds without fixed local dimensions. The recent all-order universal asymptotic-rank **local dimension** bounds Liu [Hexagon 2612.05939v1](https://hexagonmath.org/pdf/2612.05939v1), Yan–Gan [2612.05934](https://hexagonmath.org/2612.05934) and Alman–Conner–Michałek–Vassilevska Williams [2612.05793](https://hexagonmath.org/2612.05793) do not bound geometric border rank uniformly in arity from all-cut ranks. Shpilka's [ECCC TR26-314 revision1](https://eccc.weizmann.ac.il/report/2026/314/) proves hitting sets for any-order read-once oblivious algebraic branching programs, not a bounded commuting-core or CP border-rank theorem. Direct searches Dec29 also checked relevant arXiv/GitHub/Hexagon terminology; no equal-scope proof found. This is not a new square MM exponent or a claim about a fixed numerical accuracy model.

## 1. Minimal anchors by generic tensor contraction

Work over K. One-site flattening images contain T in their tensor product: apply local projections that are identity on those images, one site at a time. Thus each local dimension may be taken ≤r, with all original rank bounds preserved in both directions. Regard T as a multilinear scalar form on the dual local spaces. The r=1 case is immediate by the one-site rank-one conditions: T is a pure tensor. Below r≥2.

We first prove a general anchor lemma. Suppose F(x_1,...,x_h) is a multilinear map into K^r whose values linearly span K^r. Then some at most r−1 variable sites A0, with fixed values at every other site, suffice for the restricted map to span K^r.

For A⊆[h], assign algebraically independent coordinates z at sites outside A. Define W_A(z) to be the span, over K(z), of the values F(x_A,z) as x_A ranges over pure basis tuples. Write ρ(A)=dim W_A(z), the generic contraction-image dimension. We have ρ(∅)=1 and ρ([h])=r. It is monotone under enlarging A. If ρ(A∪{i})=ρ(A), then after extending scalars to K(z) the two spaces coincide, because the first space contains the second by expansion in the basis at site i and they have equal dimensions. Thus every normalized nonzero Plücker coordinate of W_A is a rational function independent of the variables at i. If this happens for every i outside A, all normalized Plücker coordinates belong to K: the intersection of the rational-function subfields omitting one disjoint coordinate block at a time is K. This elementary field fact follows, for example, by comparing coefficients of reduced numerator/denominator polynomials in each block, or by the intersection formula for independent indeterminates. Hence W_A is a fixed K-subspace. All F-values lie in it: the rational-function equations defining membership, valid generically, are polynomial identities in the input coordinates. This contradicts the spanning assumption unless ρ(A)=r. Therefore from every A with ρ(A)<r there is some i outside A increasing the rank. Start at ∅, increase ≤r−1 times, and then choose actual fixed outside values where a nonzero r-minor stays nonzero. The field is infinite. This proves the lemma; no genericity of the original F is assumed.

Choose a cut A|B attaining r. Its rank factorization is T(a,b)=f(a)g(b) with f a row and g a column of length r, both multilinear and with full spans over pure inputs. Apply the lemma to each bank independently, obtaining A0⊆A and B0⊆B, |A0|,|B0|≤r−1. Fix outside values x_i^0 at the remaining sites I=[k]\\(A0∪B0) so that both anchor spans are full. The two independent bank choices are compatible because their original variable sets are disjoint. Pick r pure input tuples α_1,...,α_r on A0 and β_1,...,β_r on B0 giving independent evaluation rows/columns. Define the r×r matrix

 M_0=(T(α_j,β_l,x_I^0))_{j,l}.

It is invertible. Define u(a)=(T(a,β_l,x_I^0))_l and v(b)=(T(α_j,b,x_I^0))_j. Empty sets are interpreted by the scalar tensor product convention.

## 2. A global product identity, rather than a chain of unrelated factorizations

For J⊆I and values x_J, let M_J be (T(α_j,β_l,x_J,x^0_{I\\J}))_{j,l}; M_empty=M_0. All M_J are actual evaluations of the original tensor in fixed anchor charts. The cut (A0∪J)|(B0∪(I\\J)) has rank at most r and contains the same invertible pivot M_0 using the basepoint on each part. In a rank-r matrix with an invertible r×r pivot every entry is its row on the pivot columns times the pivot inverse times its column on pivot rows. This holds also for arbitrary multilinear product covectors by linearity. Therefore for disjoint J,L⊆I,

 M_{J∪L}(x_J,x_L)= M_J(x_J) M_0^{-1} M_L(x_L).             (1)

Indeed use the cut above with J on the left, all L on the right, and set all unmentioned input sites to their basepoints. Exchanging J and L gives the reverse order too. Let N_i(x_i)=M_0^{-1} M_{\{i\}}(x_i), a linear matrix bank satisfying N_i(x_i^0)=I_r. Equation (1) gives

 M_0^{-1}M_I(x_I)=\prod_{i\in I}N_i(x_i),
 [N_i(x),N_j(y)]=0\quad (i\ne j),                         (2)

for all choices, the product order arbitrary. Two further rank-r pivot identities, first for the cut A0|(B0∪I) and then for (A0∪I)|B0, give

 T(a,b,x_I)=u(a) M_0^{-1} M_I(x_I) M_0^{-1}v(b)
            =u(a)\left(\prod_{i\in I}N_i(x_i)\right)w(b),  (3)

where w(b)=M_0^{-1}v(b). More explicitly the first cut expresses T(a,b,x_I) as u(a) M_0^{-1} times the column (T(α_j,b,x_I))_j; the second expresses this entire column by M_I M_0^{-1}v(b). These are the same fixed pivot matrices for all splits, with no incompatible gauge choices. Only distinct-site commutation was proved so far; a single bank need not commute internally.

## 3. A rank-one alternating form bounds the number of exceptional sites

For each site i whose bank is not internally commuting choose actual bank matrices P_i,Q_i with [P_i,Q_i]≠0. Equation (2) implies that each chosen pair from different sites commutes in all four pairings. Over the infinite field choose one row ξ and one column η such that ξ[P_i,Q_i]η≠0 simultaneously for all these finitely many i: each condition is a nonzero polynomial in independent coordinates, and their product is nonzero.

The bilinear alternating form on M_r(K)

 Ω(X,Y)=ξ(XY−YX)η

factors through X↦(ξX,Xη). The image lies in the linear space of pairs (b,c) with bη=ξc, dimension 2r−1 since ξ,η are nonzero. The induced form is (b,c),(b',c')↦bc'−b'c, alternating also in characteristic two. Its rank is even and at most 2r−2. On the list of selected P_i,Q_i the Gram matrix for Ω is block diagonal, one nonsingular alternating 2×2 block per i, since different-site matrices commute. Its rank is twice the number of selected sites. Consequently there are at most r−1 exceptional sites E. This is stronger than counting independent matrices in a space of dimension r². All matrices of all remaining banks C=I\\E commute with each other, even within a site. Every exceptional bank still commutes with every remaining bank, so they may be moved to the anchor side of (3) without changing the product.

## 4. A common finite evaluation bank for unboundedly many commuting sites

Let A be the commutative unital subalgebra of M_r(K) generated by the remaining banks. Since K is algebraically closed and A acts on K^r, choose a decomposition into common primary blocks W_j, j=1,...,h, of dimensions q_j≥1 summing to r, with a simultaneous upper triangular basis in each block and with the same diagonal character on the whole block. For completeness, commuting matrices have a common eigenvector, inductively a common triangular basis; the finite-dimensional commutative algebra decomposes by its finitely many joint characters, equivalently choose one generic linear combination of a finite basis of A separating all diagonal character lists and take its generalized eigenspaces. Each block contains only one character, and the remaining strictly upper triangular components commute. This argument works in all characteristics over K. Write the restriction of each bank to W_j as

 N_i(x_i)|_{W_j}=λ_{ij}(x_i)I_{q_j}+\sum_{a=1}^{d_j} n_{ija}(x_i) Z_{ja}.

Here Z_{ja} is a basis of the span of the strictly upper triangular parts of all remaining bank matrices restricted to this block; d_j≤q_j(q_j−1)/2, the matrices commute, and λ,n are linear forms on the single site i. Products of q_j radical matrices vanish by strict upper triangularity, without any smoothability assumption. The same exceptional products commute with all N_i, hence (3) may be evaluated with the exceptional site variables in the row factor and with w on the column. Denote the resulting multilinear coefficient depending on all core sites (A0,B0,E) by L_j: it is a linear map from Mat_{q_j}(K) to the space of multilinear forms on those core sites. It is simply the operation insert the j-th diagonal block of the remaining product into (3), with other blocks zero. The block basis change is common and constant.

Set s_j=q_j−1. In d_j commuting formal variables z, consider

 F_j(z;x_C)=\prod_{i\in C}(λ_{ij}(x_i)+\sum_a n_{ija}(x_i) z_a).

Its coefficient F_{j,α}(x_C) multiplies the matrix Z_j^α under substitution; terms with |α|>s_j vanish exactly. To represent the evaluation by a bounded number of decomposable polynomials **independent of |C|**, choose H_j=binom(d_j+s_j,s_j) points y_1,...,y_{H_j}∈K^{d_j} with invertible evaluation matrix V_{p,α}=y_p^α (|α|≤s_j). Such points exist because independent monomials remain independent as functions on an infinite field, and a spanning set of evaluations of dimension H_j contains a basis. For d_j=0 the sole empty point and constant monomial suffice. Let W=V^{-1}, and let

 C_{jp}(t)=\sum_{|α|≤s_j} t^{s_j−|α|} W_{αp} Z_j^α.

This matrix polynomial has degree≤s_j. For every choice of x_C, expanding yields the exact polynomial identity

 \sum_{p=1}^{H_j} C_{jp}(t) F_j(t y_p;x_C)
 =t^{s_j}\prod_{i\in C}N_i(x_i)|_{W_j}+O(t^{s_j+1}).   (4)

Indeed the low-degree terms use \sum_p W_{αp} y_p^β=δ_{αβ} for |β|≤s_j, giving exactly the desired order. Every term with |β|>s_j has exponent s_j−|α|+|β|≥s_j+1. There are finitely many terms; this is divisibility in a polynomial ring, not an analytic estimate. When C is empty the product is the identity and the identity still holds. Each scalar F_j(t y_p;x_C) is a pure product over all remaining site variables; its linear factors have degree at most one in t.

Apply L_j to C_{jp}(t), multiply (4) by t^{r−1−s_j}, and sum over j. The result is a polynomial family S(t)=t^{r−1}T+O(t^r). It is a sum of at most \big(\sum_j H_j\big)\prod_{i in core} dim V_i products of local linear forms: expand each L_j(C_{jp}(t)) in the fixed monomial basis on individual core sites, put its polynomial coefficient into one local factor, and use the exact free-site product above. For r≥2 the core has both nonempty anchors; the r=1 case was already separated. The number of core sites is at most 3r−3 by §§1/3, and each dimension≤r. The total evaluation bank size is at most r binom(r²+r−1,r−1), since h≤r, d_j≤r², s_j≤r−1. This proves the stated B(r), polynomial degeneration order ≤r−1, and geometric border rank bound. Over an infinite algebraically closed field the coefficient of t^{r−1} of S(t) is a linear combination of at most deg S+1≤k+r distinct evaluations, by univariate interpolation, each of actual rank≤B(r). Thus the ordinary rank grows at most linearly in k. The formal degree bound uses at most |C| linear factors and the total core coefficient degree at most r−1. There is no claim of low numerical condition or small coefficients.

## 5. Scope and consequences

The answer to the exact all-bipartition rank question is therefore uniform even when site dimensions vary. Because one-site ranks are included, enormous nominal dimensions cause no change. The representation isolates a bounded genuinely noncommuting core and then an arbitrarily long commuting family, with a single common evaluation scheme rather than an independent bank at each length. It is an algebraic statement about order-growing complexity; it does not assert a polynomial dependence on r, asymptotic optimality of B(r), approximate stability, finite-base-field exact rank, or any change to the matrix multiplication exponent.

A genuine lower comparison is already W_k: maximum cut rank 2 for k≥2, geometric border rank 2, and ordinary rank k over characteristic zero. Thus linear arity growth of the ordinary rank is necessary even at a fixed maximum cut rank. We do not refine this classical example.

The source proof passed independent hostile review of the anchor lemma, the actual all-split pivot identities, the alternating-form bound in arbitrary characteristic, and the common nilpotent interpolation bank. The supplied exact modular verifier replays 25,014 controls, including 9,664 literal all-split Schur coefficient checks, 1,360 low-order vanishing coefficient checks, 432 target coefficients, and 1,296 physical evaluation-bank checks. Independent direct replays were byte-identical to evidence.json. These finite controls supplement the algebraic proof; they are not a formalization or an exhaustive test of arbitrary tensors.
