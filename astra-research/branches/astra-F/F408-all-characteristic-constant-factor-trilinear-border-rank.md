# F408 — Constant-factor hardness of (ordinary and symmetric) trilinear border rank in every characteristic

There is one deterministic reduction from GAP E3SAT-5 to a **fully specified 0/1 symmetric three-way tensor of dimension \(n+1\) in each mode**, concise over every field, with numerical constant-factor hardness of approximation for geometric border rank, fixed-base split Laurent border rank, and real Euclidean border rank; the same promise separates the corresponding symmetric border ranks (weighted symmetric products over a fixed base field). One constant works in all fields. The literal output tensor is identical in all characteristics; the explicit rank threshold may depend on whether the characteristic is 2. Because arity is fixed, the reduction is polynomial even with the whole \((n+1)^3\) array explicitly written. The claim is about the tensor, not the associated homogeneous form in small characteristic, not ordinary rank, and not a dense matrix multiplication or exponent result.

**Matched prior, not an absolute priority claim.** Ganz [2612.05202v1](https://hexagonmath.org/pdf/2612.05202v1#page=65), Theorem 10.1 and Propositions 10.3, 10.5, already proves the constant-factor gap for sparse binary symmetric tensors in every fixed odd order over C and the cubic real gap, using this same graph-to-cubic target (at order three), the same diagonal cost with deletions and the common-plane method. Our new scope is an **actual rank gap in all positive characteristics**, including characteristic two, the same source/compiler across all fields, and a fieldwise additive transfer with arbitrary deletions. Smooth reduction mod two in the prior is a property of the associated form over the residue field, not a rank gap there. The paper's stronger characteristic-zero border cactus obstruction and smoothness restrictions are not claimed here. Ganz's earlier 2612.02001 and 2612.04058 already give exact geometric trilinear decision hardness in positive characteristic, and [2612.02657](https://hexagonmath.org/pdf/2612.02657v1) gives a stronger quantitative gap for nonsymmetric binary complex tensors. Its common-plane graph construction also adapts readily to positive-characteristic ordinary border rank by escaping the all-ones reference normalization; the symmetric, simultaneous-field F405 transfer is the focus here. [2612.02495v1](https://hexagonmath.org/2612.02495v1) is about border subrank, not rank. No claim that trilinear constant-factor hardness was unknown over C or R.

## 1. Uniform graph-to-cubic transfer

For a field K and fixed symmetric n-square matrix A, let
\[
 b_K(A)=\min_{S\subset[n],\,D\text{ diagonal}}
                 (n-|S|)+\operatorname{rank}_K(A[S]-D).
\]
In a mode with basis \(e_1,\ldots,e_n,z\), let \(T_A=\sum_i e_i^{\otimes3}+z^{\otimes3}+\operatorname{sym}(z,A)\), where the last abbreviation places z in each of the three slots and places the matrix A in the remaining two slots, adding those three tensors without any factorial. This is a symmetric tensor in every characteristic. If A is a simple graph's adjacency matrix, T is 0/1: each offdiagonal feature has one z, each other pair distinct, and the coordinate cubes have no overlap with it. The e_i squared coordinate slices and the z squared coordinate detect independent contraction coordinates because \(A_{ii}=0\). Thus every mode is concise.

For each of the following interpretations put \(K'\) equal to the displayed field: fixed-base split \(K'=K\), geometric \(K'=\overline K\), or Euclidean real \(K'=\mathbb R\). For corresponding ordinary and symmetric **border** ranks,
\[
  n+b_{K'}(A)\ \le \ \underline R(T_A)
    \ \le\ \underline R_{\rm sym}(T_A)
    \ \le\ n+b_{K'}(A)+2. \tag{1}
\]
The lower needs no symmetry, bounded denominators, or positivity.

## 2. Characteristic-free common plane: lower ordinary border rank

In the first role restrict to \(x\in (K')^n\) (zero z-coordinate), and in the third role keep only columns \(e_j\). With the \(e_i\) rows first and z row last, the resulting pencil has top block \(M(x)=\operatorname{diag}(x)\) and last row \(w(x)=x^\top A\). Let \(u=(1,\ldots,1)\); \(M(u)=I_n\).

For a general pencil of this format with \(M(u)=I\), suppose actual rank at most \(q=n+k\), \(0\le k<n\) (the bound is trivial for k≥n). On the dense parameter open where no first-slot summand evaluates zero at u, write the split factorization \(\binom Pp D(x)C\) with diagonal D. Absorb \(D(u)\) in C and normalize D(u)=I. Then \(PC=I\) and \(I-CP\) is an idempotent of rank k, so the kernel of \(x\mapsto pD(x)(I-CP)\) has codimension ≤k. There \(pD(x)=pD(x)CP\); commutation of diagonal matrices implies
\[
                               w(x)M(y)=w(y)M(x)
\]
for any x,y in a common plane of dimension at least \(n-k\). This is the split specialization of Ganz Lemma 9.2, not a new characteristic-zero common-plane method.

For geometric closure, work on the open of all pencils with \(M(u)\) invertible and normalize their top rows by \(M(u)^{-1}\). The incidence condition for an \((n-k)\)-plane satisfying the identity on **all** its pairs is closed (restriction of a bilinear map to the Grassmann tautological bundle); projection is proper, so a closed condition on the pencil. The exact-rank parameter open is dense before and after the allowed restriction/reference invertibility, proving the lower even for algebraic limits in arbitrary characteristic. For a Laurent split approximation over \(K'((s))\), harmlessly perturb the first-slot values by arbitrarily high order at u to avoid zeros and normalize the top by its DVR unit inverse. Intersect the plane over the fraction field with the ambient free DVR lattice; this intersection is saturated, and its residue has the same dimension, with the identity reduced entrywise. Thus the plane actually exists over \(K'\) in the split version. For real Euclidean approximations, perturb within real exact-rank parameters and use compactness of the real Grassmannian, taking a real limiting plane. Also any allowed q≥n by the reference matrix rank.

For the specified pencil, the identity says \((Ax)_i y_i=(Ay)_i x_i\) for each i. On the common plane choose S the coordinates not identically zero. There is a scalar \(D_{ii}\) with \((Ax)_i=D_{ii}x_i\) for each i∈S: take one vector with \(y_i\ne0\) in that identity. As the plane is supported on S, it belongs to \(\ker(A[S]-D)\); hence \(b_{K'}(A)\le n-\dim\mathrm{plane}\le k\). This gives the lower in (1).

## 3. Upper via symmetric two-anchor tangent, including alternating char2

First suppose a **full** diagonal completion \(M=A-D\) of rank b is supplied. The n exact products \((e_i+D_{ii}z)^{\otimes3}\) reproduce all cubes \(e_i^{\otimes3}\) and the one-z diagonal entries D. The remaining tensor has the form
\[
        \operatorname{sym}(z,M)+\operatorname{sym}(z,z,w)+h\,z^{\otimes3},
\]
where \(\operatorname{sym}(z,z,w)\) is the sum of the three placements of w and no factorial is used. Write \(M=\sum_{\ell=1}^{b'}\lambda_\ell u_\ell u_\ell^\top\). Over odd or zero characteristic take \(b'\le b\) by diagonalizing the symmetric bilinear form. In characteristic two one can take \(b'\le b+1\), over the base field itself: a nonzero norm line of norm d adjoined to a hyperbolic plane with pairing 1 can be diagonalized by \(e+x,e+dy,e+x+dy\), an orthogonal basis with all three norms d. Recursive splitting proves that a nonalternating form needs at most b dyads; if the residual is alternating, the already split nonzero norm line handles its hyperbolic planes. In the purely alternating case adjoin a norm-one line and apply the three-vector change repeatedly with d=1. Restrict its orthogonal rank b+1 diagonalization back to the original form, obtaining at most b+1 dyads, all with coefficient 1 (keep zero vectors as zero summands if needed). Rank zero uses the empty sum.

Let \(\Lambda=\sum\lambda_\ell\) and \(v=\sum\lambda_\ell u_\ell\). Using the exact ordered tensor cubes even in char2/3, a tape for the residual is
\[
 s^{-2}\sum_\ell\lambda_\ell(z+su_\ell)^{\otimes3}
   -s^{-3}(z+s^2v-s^3w)^{\otimes3}
   +(s^{-3}-\Lambda s^{-2}+h)\,z^{\otimes3}.
\]
The order −3 cube terms and order −2 weighted cube terms cancel, as do the order −1 linear terms in v. The two constant layers are the square-term moment M and the linear moment w, plus h; the second-order terms of the shifted anchor start at order \(4-3=1\). This uses at most b′+2 symmetric products, with no division by small integers and no algebraic coefficient extension. The only possible excess occurs for purely alternating M in characteristic two. In that case the above b+1 unit-weight dyads have \(v=0\): diagonal zero means the sum of their coordinate squares is zero, i.e. the square of that coordinate of v is zero. Also \(\Lambda=1\), since b is even. Replace both correcting summands by the one anchor \((-\Lambda s^{-2}+h)(z-s^2 w/\Lambda)^{\otimes3}\), whose negative cube and finite linear part are exactly what is needed and all other contributions have positive order. Now b′+1≤b+2 in that case as well. Adding the first n products proves the full-completion upper.

Now allow deletions in the optimizing \(b_{K'}(A)\). Let T the deleted coordinates, S the survivors, and \(d=|T|\). Work over \(K'(t)\) using the unit meromorphic pivot \(H=t^{-1} I_d+A[T]\) on T, after absorbing any fixed diagonal of A[T] or simply leaving it as written. Take offdiagonal cross matrix \(J=A[S,T]\) unchanged. On the S-block set
\[
          \widetilde A[S]=A[S]+JH^{-1}J^\top,
\]
keeping the other blocks of A unchanged. As \(H^{-1}=O(t)\), \(\widetilde A=A+O(t)\) entrywise. On S retain the original chosen diagonal subtraction D and on T subtract \( -t^{-1} I_d\). The full completion of \(\widetilde A\) has pivot H and Schur complement \(A[S]-D\), so its rank is \(d+\operatorname{rank}(A[S]-D)=b_{K'}(A)\). Apply the full-completion formula at \(\widetilde A\) with independent parameter s. It uses only finitely many Laurent-polynomial factors in s with coefficients in \(K'(t)\). Set \(s=t^L\) for a sufficiently large integer L: each of the finitely many positive-s coefficient errors now has strictly positive t valuation. Thus the one-variable tape has the right limiting tensor and proves the split upper without assuming base-field solvability of extra equations. Over R the rational coefficients are defined for small positive t off their finitely many poles, so it is also a real symmetric Euclidean arc. This deletion-to-limit step is distinct from the full completion hypothesis in the cited upper.

## 4. Constant-factor promise in all fields on one literal dense input

Take F405's single literal graph \(A\), let n be its number of vertices, and subtract the two CW corner slots from its YES and NO ranks to read exactly its \(b_{K'}(A)\) thresholds. The minima are the same in the base field and its algebraic closure by the F405 port construction (the admissible completion sets need not be identical). The gap in b is at least \(\gamma kM\) with one absolute \(\gamma>0\), \(n=O(kM)\), and a computable threshold \(a_{K'}=O(kM)\) from F405. The YES rank of the cubic is at most \(n+a_{K'}+2\) and the NO rank is at least \(n+a_{K'}+\gamma kM\). Any constant small source sizes may be removed by replicating the source formula on disjoint variables a fixed number of times before the construction, preserving the original promise thresholds and ensuring \(\gamma kM\ge6\). Therefore the difference is at least \(\gamma kM/2\), giving one numerical promise ratio bounded away from 1, robust to whether approximation is one-sided or two-sided. The lower on ordinary border and upper on symmetric border also give each problem individually. Output time remains polynomial if every one of the cubic array entries is materialized; no high-arity sparse convention enters this corollary.

This strengthens the fixed-format field scope of F405, not the characteristic-zero problem solved by Ganz 2612.05202. No publication.

Local exact replay: python3 f408-replay/verify_trilinear_gap_transfer.py. PASS: 212 full symmetric tapes over Q and F2/F3/F5/F7/F11, 28,646 individual cubic coefficient checks, nine char2 alternating one-anchor tapes, 68 full meromorphic-pivot specializations and 288 positive-order series checks, 144 common-plane fixtures with 1,194 pair identities. Replay checks signs, normalizations and no hidden binomial denominators; the geometric closure and hardness are the proofs, not finite-field extrapolation.
