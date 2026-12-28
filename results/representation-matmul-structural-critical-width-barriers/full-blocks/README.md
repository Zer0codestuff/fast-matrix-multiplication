# A uniform critical-width barrier for selected-representation matrix multiplication, including border separation in infinite groups

28 December 2026. **Main theorem (unconditional structural inequality).** Let (a,b,c) be positive integers, and consider multiplication of an (a\times b) matrix (A) and a (b\times c) matrix (B). Suppose a reduction to a finite family of **full square matrix multiplications** of sides (d_1,\ldots,d_m) uses arbitrary linear encoders for (A), arbitrary linear decoders for the outputs, and on the (B) side a factorization of its entry coefficients:
```
A -> U_l(A) = sum_(i,j) A_ij U^l_ij,
B -> V_l(B) = sum_(j,k) B_jk W^l_j X^l_k,   (all matrices d_l by d_l)
AB = sum_l L_l(U_l(A) V_l(B)).                       (1)
```
The labels of all three physical indices are unrestricted; the fixed matrices need not be invertible, nor satisfy any group relations. Then over **every field**,
```
abc <= sum_l min( b d_l^2, c d_l^2, d_l^4).           (2)
```
The same holds for a geometric border degeneration of this form with fixed block sizes, allowing Laurent/analytic coefficient functions. If (b\le c), for each (0\le \alpha\le2),
```
sum_l d_l^(2+alpha) >= ac b^(alpha/2).                (3)
```
More generally replace (ac b^{\alpha/2}) by (abc / \min(b,c)^{1-\alpha/2}). If both encoders are factorized as in any group-representation realization, one may take the smallest of all three physical sides in this expression (cyclically re-dualize the trilinear tensor, or use the second factorized input with the alternative cut). Thus with (D=\max(ab,bc,ac)) and (k=\min(a,b,c)), the bound is (D k^{\alpha/2}).

**Conditional arithmetic consequence.** Assuming the named 24 November 2026 OpenAI square asymptotic-rank theorem over the field in question and ordinary asymptotic spectral duality, the full independent block product tensor has geometric border rank and exact rank at least (D k^{1/8}) in the two-factorized case; its formal scalar arithmetic work is at least (D k^{1/8}/2). At the ordinary critical thin dimensions (N\times\lfloor\sqrt N\rfloor\times N), this means
```
Omega(N^(2+1/16))
```
instead of the attainable ordinary matrix multiplication exponent two. This includes arbitrary finite or infinite groups, arbitrary selected finite-dimensional representations, exact and border-separating functions of the ITCS 2025 framework, and arbitrary fused implementation of the **independent full block multiplication map**, not merely an FFT cost estimate. It is not a bound on ordinary matrix multiplication, STPP, arbitrary oblique encoders, modular group algebra multiplication outside a full-block realization, or a method that computes just selected entries/linear forms from specially correlated block inputs without invoking full block multiplication. No assumptions about the sizes of the ambient group, irreducibility, semisimplicity, uniform representation degrees, or the largest character degree are used in (2)–(3).

## 0. Direct state of the art and precise comparison

* Cohn–Umans, [A group-theoretic approach to fast matrix multiplication, FOCS 2003](https://arxiv.org/abs/math/0307321), and Cohn–Kleinberg–Szegedy–Umans, [Group-theoretic algorithms for matrix multiplication, FOCS 2005](https://people.csail.mit.edu/virgi/6.890/papers/groupmatrix.pdf), use the group-algebra product and representation multiplication. Their simultaneous TPP framework is broader and is excluded here.
* Blasiak–Cohn–Grochow–Pratt–Umans, [Matrix multiplication via matrix groups, ITCS 2023](https://arxiv.org/abs/2204.03826), controls TPP through the smallest nonlinear irreducible degree, with finite group examples. The uniform inequality here does not use a lower bound on that parameter.
* Cohn et al., [Finite matrix multiplication algorithms from infinite groups, ITCS 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/html/LIPIcs.ITCS.2025.18/LIPIcs.ITCS.2025.18.html), §2.1 Definition 2.1 and Theorem 2.2 (including the proof, displayed equations (2.1)–(2.2)), explicitly allow **selected** finite-dimensional representations of an infinite group, rather than computing the full group ring product. Theorem 2.6 in §2.2 extends this to border separation. Their lower constraint is ((abc)^{\omega/3}\le\sum d_l^\omega), obtained by cyclically symmetrizing the rectangle. At (a=c=N,b=\lfloor\sqrt N\rfloor) and (\omega=9/4) this exponent is (15/8<2), even before the ordinary output-dimension restriction. Our structural inequality gives (33/16>2), with no degree bound or group hypothesis except the actual representation-linear maps. This directly closes the possibility of a quadratic critical-width exponent through their full independent representation multiplications, including the border version.
* Christandl et al., [Barriers for rectangular matrix multiplication, 2025](https://link.springer.com/article/10.1007/s00037-025-00264-9), study laser methods and related tensor routes, not this arbitrary representation-selection factorized map. The 2026 class-2 nilpotent subgroup TPP work [arXiv:2602.15796](https://arxiv.org/abs/2602.15796) concerns TPP volume. Coherent configurations [Cohn–Umans, arXiv:1207.6528](https://arxiv.org/abs/1207.6528) concern support rank in more general algebras; no claim about support-rank embeddings.
* [OpenAI, The matrix multiplication exponent is nine fourths, 24 November 2026](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), is the explicitly named conditional input for actual full-block arithmetic work. The purely structural degree constraint needs none of it. Over a fixed field, its asymptotic-rank consequence and the standard spectral theorem give the lower bound for full independent blocks in §3.

28 December current arXiv/GitHub/2025–26 direct-paper searches for rectangular group representations, separating-function degree/representation bounds, Fourier-block critical-width barriers, factorized matrix encoders and rank flattening did not identify an equal-scope structural law (2)–(3). The primary ITCS 2025 exact and border separation hypotheses were checked directly. This is a bounded novelty check, not an absolute precedence assertion.

## 1. The physical-index reshuffle

Use (i\in[a],j,j'\in[b],k\in[c]), and write (o=(i',k')\in[a]\times[c]) for a label of the final (ac)-dimensional output. Let the coefficient of (A_{ij} B_{j'k}) in output (o) be (H_{(i,k,j),(o,j')}). This reindexing defines a linear reshuffle of the entire coefficient tensor into an (abc\times abc) matrix, without any restriction on the tensor. For ordinary multiplication this is precisely
```
H[(i,k,j), (o,j')] = delta_(o,(i,k)) delta_(j,j'),
```
so its rank is (abc).

For just one block of side (d), represent the output decoder (L(M)_o=\sum_{p,q}\Lambda_{o,pq} M_{pq}). Its contribution in these same row and column coordinates is
```
H_l[(i,k,j), (o,j')]
    = sum_(p,q,s,t) U_ij[p,s] X_k[t,q] · W_j'[s,t] Lambda_o[p,q].
```
There are exactly (d^4) choices of ((p,q,s,t)), hence the displayed outer-product factorization gives rank at most (d^4) over any field. Notice that (U_{ij}) may depend jointly and arbitrarily on both raw (A) indices. This is not a standard 3-leg flattening of the original rank-one product slots; it deliberately splits one physical matrix coefficient index pair and uses its matrix-product factorization.

A second bound is immediate from the actual output image. For each fixed (j'), the column coordinates indexed by (o) are in the same decoder-image space of dimension at most (d^2) (equivalently, each row vector restricted to this column slice is a linear combination of the (d^2) decoder coefficient vectors). Across the (b) independent slices their span has dimension at most (bd^2). Symmetrically, for each fixed (k) the row vector as a function of (i,j) belongs to the coefficient space of the first linear encoder, dimension at most (d^2), since the coefficient is linear in (U_{ij}). Across (c) slices, rank is at most (cd^2). Thus
```
rank H_l <= min(d^4, b d^2, c d^2).
```
The sum of the (H_l) is the identity reshuffle (H), proving (2) by matrix rank subadditivity. No traditional tensor-rank additivity assumption is used.

For border separation, assume (1) holds up to higher-order terms in a parameter after any usual common rescaling, with the coefficient tensor tending to the ordinary multiplication tensor. The displayed per-block rank bound holds for every nonzero parameter where expressions are defined (or literally over the corresponding Laurent series field). Common scaling can be absorbed into the decoders. Matrix rank at most the sum of these bounds is closed: all larger minors vanish identically, and vanish in the coefficientwise limit. Thus (2) holds for geometric or analytic border realization as well, even if individual block terms have poles that cancel in the full sum. One can equivalently take a formal valuation-ring specialization of the regular total tensor. No compactness or selection of limits of block subspaces is needed.

## 2. Full representation multiplication, including infinite-group and border-separation constructions

In the exact ITCS 2025 notation the encoder is
```
Abar = sum_(x,y) A_xy x y^(-1),
Bbar = sum_(y,z) B_yz y z^(-1).
```
For any selected representation \(\rho:G\to GL_{d}(F)\), its linear extension to the group algebra has entry coefficients
```
U_xy = rho(x) rho(y)^(-1),
W_y = rho(y),    X_z = rho(z)^(-1).
```
This is exactly (1); neither faithfulness nor irreducibility is required. Each separating function is a linear combination of matrix coefficients of the selected representations. Applying it to the group-algebra product is therefore an arbitrary linear functional of the `rho(Abar) rho(Bbar)` blocks, giving precisely the decoder in (1). The TPP and separating-function assumptions guarantee correctness but are not used in the proof of (2). The same explicit factorization holds for the usual parameter families in Theorem 2.6. A common leading power of the parameter can be placed in the decoder and the limit is covered by §1. The number of selected representations, their degrees, and the group are allowed to depend arbitrarily on the dimensions. For a finite group the full group Fourier decomposition is a special case (over a splitting field in nonmodular characteristic).

Because both the (A) and (B) encoders factorize in a representation-based reduction, if the least physical coordinate is (a) rather than (b,c), use the reshape that splits the first input coefficient matrix, placing its two endpoints on opposite sides and the two other modes wholly on opposite sides. This is the §1 computation with roles swapped and transposition of the product if needed. The least over the two input-side cuts is exactly (k=\min(a,b,c)). For the critical rectangle this extra symmetry is unnecessary: the one (B)-factorization already gives (b=k).

Dividing (2) by (s=\min(b,c)), and comparing each term separately,
```
abc/s <= sum_l min(d_l^2,d_l^4/s)
       <= s^(-alpha/2) sum_l d_l^(2+alpha),  0<=alpha<=2.
```
If (d_l^2\ge s), the guard is (1\le (d_l^2/s)^{\alpha/2}). If (d_l^2\le s), it is ((d_l^2/s)^{1-\alpha/2}\le1). This proves (3), with leading constant exactly one. For any two-factorized input representation one obtains (\sum_l d_l^{2+\alpha}\ge D k^{\alpha/2}). In particular all scalar characters ((d_l=1)) require at least (abc) product slots unconditionally, even if their linear decoder is arbitrary.

## 3. Actual full independent block complexity, conditional on the named asymptotic-rank input

Under the named theorem the asymptotic rank of square matrix multiplication (M_d) is (d^{9/4}). By standard asymptotic spectral duality there is a spectral point attaining (2^{9/4}) on (M_2). For any integer (d), compare (d^h) with the adjacent powers of two and pad, then take (h)-th roots. The same point has value (d^{9/4}) on every square tensor (in particular every selected degree). Its value on the direct sum (S=\bigoplus_l M_{d_l}) is therefore exactly (\sum d_l^{9/4}). The actual rank and geometric border rank of (S) are each at least its asymptotic rank, which is at least that value. This is a lower bound even for a fused algorithm of all the independent full block products; there is no assumption of finite-rank direct-sum additivity or separate FFT evaluation. A method that computes only the restricted product on the original jointly encoded inputs need not pay the complexity of (S), and is not included.

For formal arithmetic work over the same field, ordinary bilinearization with two square-zero increments at a generic base point shows a scalar multiplication or division gate contributes at most two new products of first-bank and second-bank linear forms. For division, if (z=u/v), its mixed coefficient is
```
z_AB=(u_AB-z_0 v_AB-z_A v_B-z_B v_A)/v_0,
```
where the single-bank coefficients are linear in their respective increments. Linear propagation of preceding mixed coefficients does not add rank-one terms. The formal work is therefore at least half the exact rank of (S). Exact arithmetic full-product algorithms, and the corresponding full-block degeneration budgets, are thus bounded by (3) with (\alpha=1/4). Over arbitrary finite fields the structural inequality is literal; if needed, pass to the algebraic closure for geometric rank and apply the named all-field theorem there. A universal all-ring full-block implementation is in particular constrained over \(\mathbb C\).

At (a=c=N,b=\lfloor\sqrt N\rfloor), the bound becomes (N^2b^{1/8}/2=\Omega(N^{33/16})). More generally if an ordinary (N\times K\times N) computation uses rectangular coordinate boxes each realized by such a full-block reduction, and every elementary product monomial is covered, then the total work is at least
```
(1/2) sum_j V_j k_j^(-7/8) >= (1/2) N^2 K^(1/8)
```
where (V_j) is box volume and (k_j\le K) its smallest side. This asserts only separate full-block calls, permitting arbitrary overlap of coordinate boxes, not arbitrary oblique re-encodings.

These results do not depend on the independent finite-group Plancherel-character moment argument, which gives a weaker finite-group-only polynomial loss and a separate group-structure conclusion. The current proof applies without that theory or even a group.

## Reproduction

Execute `bash replay.sh` (Python 3 only). The script forms complete coefficient tensors for general random small block encoders over four prime fields, verifies the literal four-index reshuffle factorization, exact rank and both physical slice-space caps, checks arbitrary sums, constructs exact rectangular multiplication via both scalar slots and factorized (d>1) square blocks, and checks character separation over cyclic groups by actual finite-field Fourier coefficients. It checks all integer-power degree-moment guards and panel accounting with no floating arithmetic. These finite exact controls support the proof, not replace it; the large-dimensional conclusion follows from the rank argument above, and the arithmetic interpretation explicitly uses the named 2026 input.
