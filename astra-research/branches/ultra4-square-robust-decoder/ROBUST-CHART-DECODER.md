# Exact recovery of a multiplication tensor under arbitrary low multilinear-rank corruption

Let \(n\ge3\). The observed tensor is \(S=T'+E\), where \(T'\) is an unknown tensor in the orbit of ordinary \(n\times n\) matrix multiplication under independent invertible factor maps. The perturbation \(E\) is arbitrary except that its three flattening ranks are at most \(r<n/2\). It may be dense and need not be a sum of only \(r\) products. The task is to recover \(T'\) in the observed bases, not just recognize its isomorphism class.

**Result.** In sufficiently large finite fields of characteristic \(>n^2\), there is a randomized polynomial-time recovery algorithm. There is also a characteristic-zero version over Q using standard arithmetic-circuit factoring, determinant equivalence over number field extensions of degree at most \(n\) per mode, and exact arithmetic in their compositum. The polynomial arithmetic bound uses existing exact factoring and determinant-equivalence algorithms as subroutines, not an unrestricted matrix multiplication speedup. Recovery is unique in the stated radius, and fails information-theoretically from radius \(\lceil n/2\rceil\).

## 1. Find each matrix chart

At a contraction \(X\) on the first input leg, an uncorrupted slice matrix is \(S^0_X=A(I_n\otimes M(X))B\), where \(M\) is an unknown linear isomorphism to \(M_n\) and A,B invertible constant maps. An arbitrary restructuring of rows and columns in this expression can be absorbed into A,B. The error slice has the form \(U L(X)V\) for constant row and column supports of size at most r. Denote the hidden determinant by \(f(X)=\det M(X)\). Then
\[
  \det S_X = f(X)^{n-r} H(X).
\]
To prove divisibility, use the determinant identity over the rational function field in X,
\[
 \det(S^0_X+UL(X)V)
 = \det(S^0_X)\det\!\bigl(I+L(X)V(S^0_X)^{-1}U\bigr).
\]
The inner determinant has size at most r, and \((S^0_X)^{-1}\) has common denominator \(f(X)\). The outer determinant is a nonzero constant times \(f(X)^n\). Multiplying through gives the stated polynomial divisibility (empty update when \(r=0\)).

The observed determinant polynomial is not zero. The kernel of the error's first flattening has codimension \(\le r<n\), so it contains a physical invertible matrix after scalar extension, by the dimension bound \(n(n-1)\) on singular matrix subspaces. At that reference the two slices agree and are invertible. This argument proves nonvanishing as a polynomial over the input field, regardless of available finite field evaluation points.

The hidden f is irreducible of degree n. Since the total degree of the observed determinant is \(n^2\), the residual H has degree at most \(nr<n(n-r)\). Thus f, up to scale, is the unique irreducible degree-n factor with multiplicity at least \(n-r\). Lower-degree factors of H can have high multiplicity; they are not selected. Standard randomized arithmetic-circuit factorization recovers a circuit for f. Its unknown scalar is harmless for determinant equivalence, since it is absorbed by scaling one matrix row. The [Garg–Gupta–Kayal–Saha determinant-equivalence algorithm](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2019.62) produces an invertible linear matrix chart. The usual determinant preserver theorem implies that its discrepancy from the hidden chart is a matrix sandwich, possibly composed with transposition. Apply this independently in all three modes. For the finite-field statement use field size at least \(10n^4\), the published threshold; the chosen characteristic more than suffices for its restriction.

Over Q the cited construction supplies a chart over a field extension of degree at most n for each factor. The three extensions can be combined in degree at most \(n^3\). The true tensor \(T'\) has rational entries under the promise, so a correct result descends to Q. The extraction and downstream steps do not require solving for field-valued primitive idempotents over Q itself.

## 2. Recover the junction maps by linear algebra

Test the eight possible choices of local transposes for the three recovered charts. In the correct choice the hidden tensor has the form
\[
 T'(X,Y,Z)=\operatorname{tr}(X P Y Q Z R)
\]
for invertible unknown \(P,Q,R\).

Fix a nonzero row direction v, and consider \(X=u v^{\mathsf T}\) for all columns u. Take the span \(\mathcal S_v\) of all observed B coefficient covectors in \(S(X,\cdot,Z)\) as u and Z vary. The clean span is the whole ruling \(\mathcal U_v=(P^{\mathsf T}v)\otimes K^n\). It is **contained** in \(\mathcal S_v\), even though the clean tensor is unknown. Indeed the \(n\)-dimensional space \(u\mapsto uv^{\mathsf T}\) has a nonzero member annihilating the first error marginal, which imposes at most r independent linear constraints. At that fixed nonzero u, varying Z alone produces every coefficient of the clean ruling. Conversely the observed span is contained in the sum of the ruling and the B-side error support, so \(\dim\mathcal S_v\le n+r<2n\).

The unique full ruling \(p\otimes K^n\subseteq\mathcal S_v\) is found by linear algebra: solve the homogeneous constraints \(p\otimes e_j\in\mathcal S_v\) for each right basis vector \(e_j\). The solution is precisely the one-dimensional ray of \(P^{\mathsf T}v\). Any two independent solution directions would give a \(2n\)-dimensional direct sum inside \(\mathcal S_v\). No search for rank-one matrices or numerical singular-space selection is needed.

Get these rays at \(v=e_i\) and \(v=e_1+e_i\). The first set gives a basis up to independent scalars; the sums fix their relative scalars, leaving only an overall scale. Rotate the inputs to recover \(Q,R\) in the same way. Reject an orientation if it fails these dimension or invertibility tests. A remaining orientation gives a candidate \(T_0\) up to one scalar, since the scales on the three junctions multiply.

## 3. Fix the scale and certify

At an invertible slice reference for \(T_0\), multiply the observed slice by the inverse of the candidate slice. In the correct orientation the true scalar is an eigenvalue of geometric multiplicity at least \(n^2-r\), hence algebraic multiplicity at least \(n^2-r\). That factor is unique above half the characteristic polynomial degree. Factor the characteristic polynomial to identify it, and verify that the recovered tensor has the stipulated three error marginal ranks. Wrong orientations cannot give a different valid candidate: if two did, their difference would have every marginal rank at most \(2r<n\), contradicting the sharp orbit separation proved in the preceding checkpoint. Verification only uses exact linear algebra on the supplied tensor and the recovered result.

The uniqueness radius is sharp. Use the explicit one-leg coordinate transvection from the orbit separation theorem, whose difference is a sum of n products. Split that difference into floor and ceiling halves. The intermediate observation then has defect marginals at most \(\lceil n/2\rceil\) from two distinct orbit points. This example works over every field, including F2. The recovery algorithm itself is only claimed under the field conditions needed for the stated factoring/equivalence subroutines.

## What was known and what is being added

The determinant-equivalence subroutine is from the cited ICALP 2019 work. The determinant/trace-of-products equivalence for uncorrupted tensors is also studied by [Gupta, Saha and Thankey](https://arxiv.org/abs/2006.08272); the finite-field matrix algebra machinery should not be attributed to this note. Randomized arithmetic-circuit factorization is due to [Kaltofen, as stated in Theorem 7.2 of Kabanets and Impagliazzo](https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf). The new candidate inference here is the noise-tolerant factor extraction, the clean-ruling linear recovery, and their sharp uniqueness radius under arbitrary multilinear-rank corruption. A historical priority claim is not made.
