# An elementary polynomial obstruction for the moving-conic branch

**Analytical sublemma; not yet a unified Lean terminal.** This proof uses precise homogeneous kernel data from the Hinv branch of the proposed matrix multiplication argument. It does not derive those physical data here.

Let k be algebraically closed. Let L be a four-dimensional linear space of 3 × 3 matrices, coordinatized by X0,...,X3. Suppose there is a homogeneous polynomial map k(s,t) into L of degree six, with no common projective zero, for which the matrix T(k(s,t)) has rank two and its right kernel is the line of a(s,t)=(s²,st,t²). Assume furthermore that this is the unique projective normal test in L killing a(s,t). A nonzero response quadratic Q_R is the determinant of a linear map L→Mat₂, with Q_R(k)=0; on all nonzero normal matrices with Q_R=0 the physical rank-one obstruction ensures rank two. Under these premises there is a contradiction.

## 1. Concrete degree-six kernel data

In the branch in question an invertible linear matrix H6 sends the homogeneous binary degree-five monomials to a pair of three-vectors u,v by inverse multiplication. The three columns of k are −t u, s u−t v, s v. They are homogeneous of degree six and satisfy T(k)a=0 by cancellation. The injectivity of multiplication by the nonzero binary linear form and invertibility of H6 ensure nonvanishing, including at infinity. The uniqueness of the normal line is an explicit kernel-data premise, not a mere generic rank assumption.

## 2. A 61-dimensional restriction image

The adjugate of T(k) has homogeneous degree-twelve entries. Its columns all lie in the primitive right kernel a(s,t) over the fraction field. Coprimality of the components of a forces each column to be a times a polynomial ℓ_j, homogeneous of degree ten. The ℓ_j have no common projective root since T(k) has rank two everywhere. Choose two constant linear combinations L₀,M₀ of the ℓ_j which are coprime: choose a nonzero L₀ and choose M₀ nonvanishing at its finitely many projective roots, including infinity.

Let P_d denote the space of binary forms of degree d. The restrictions of homogeneous ambient quadratics contain L₀P₂ and M₀P₂, because every adjugate entry is an ambient quadratic. Products of five such restrictions give the subspace
\[
\sum_{i=0}^5 L_0^i M_0^{5-i}P_{10}\subseteq P_{60}.
\]
It equals all P₆₀. Indeed the map from six copies of P₁₀ has a five-dimensional kernel: reduce any relation modulo L₀, use coprimality to obtain p₀=cL₀, subtract the adjacent scalar relation (cL₀,−cM₀), divide by L₀, and continue. The five adjacent syzygies are independent by their first nonzero positions. Thus the image dimension is 6·11−5=61. In particular the ambient degree-ten restriction has rank at least 61.

## 3. Nondivisible cubic determinant

Let D(X)=det T(X). Choose an irreducible homogeneous factor Q of Q_R with Q(k)=0; it has degree q=1 or 2. If Q does not divide D, the two homogeneous restrictions Q and D give independent ideal multiples modulo their product, by unique factorization. In the 286-dimensional space of degree-ten forms in four variables the relation space contains Q·P_{10−q}+D·P₇ with intersection QD·P_{7−q} (here P denotes four-variable forms). Its dimension for q=2 is 165+120−56=229, leaving image dimension at most 57. For q=1 it is 220+120−84=256, leaving at most 30. Both contradict 61.

## 4. Divisible cubic determinant

If Q divides D, every nonzero point on Q corresponds to a rank-two matrix by the premise. The response quadratic comes from a two-by-two determinant. If the response map has rank four, it is the ordinary Segre quadric ad−bc; if it has rank three, the image hyperplane normal is either rank one, giving a split determinant, or rank two, giving a symmetric 2×2 determinant ad−b² and one extra cone coordinate. Rank at most two gives a split binary quadratic over k. Thus Q is a plane, smooth Segre quadric, or integral cone. This holds in characteristic two as well.

On each of these standard parameter spaces the rank-one adjugate factors polynomially as a primitive right vector times a polynomial left row: take a nonzero column, divide by the gcd of entries, and all other columns are polynomial multiples by unique factorization. Homogeneity or multihomogeneity of the factors follows from the highest and lowest graded terms in a domain. Rank two everywhere gives no projective basepoint for the primitive vector.

* **Plane.** In three plane coordinates the adjugate is homogeneous of degree two. Its primitive right vector has degree d≥0 and no basepoint. Substitution of the sextic k gives a primitive binary tuple of degree 6d proportional to the primitive degree-two tuple a. Primitive proportional polynomial tuples differ by a nonzero constant, so their degrees coincide, impossible.

* **Smooth quadric.** Substitute Segre coordinates x_i y_j. The adjugate is bihomogeneous of degree (2,2). Its primitive right vector has nonnegative bidegree (c,d). The binary sextic response coordinates factor as two primitive binary pairs x,y of degrees p,q with p+q=6. The resulting primitive kernel vector has degree cp+dq=2. If c,d are both positive this degree is at least six. If one is zero the right kernel is constant along an entire ruling through each k point, contradicting the unique projective normal line for a(s,t).

* **Cone.** Substitute (p²,pq,q²,z), with weights (1,1,2). The adjugate is weighted homogeneous of degree four. Its primitive kernel vector has weighted degree c; nonvanishing at the vertex (0,0,1) forces c even. Each such monomial descends to an ordinary homogeneous polynomial of degree c/2 in the cone coordinates, because the total p,q exponent is even. The descended tuple has no basepoint. Substitution of k produces a primitive tuple of degree 6(c/2), again not two.

This excludes every nonzero response quadratic under the exact stated premises, without genus, Picard groups, or a separability hypothesis.

## Related elementary compression guard

Suppose a fixed three-dimensional literal matrix space has projected rank at most two modulo the variable column pointbank of a rational generic column η. Let M_j be its three constant column maps applied to coefficients. A nonzero combination gives η⊗f. At least one f_j is nonzero, so M_j λ=f_jη implies M_j is nonsingular (otherwise a fixed nonzero left normal would annihilate symbolic η). Every M_k M_j^{-1} then preserves the symbolic generic line. Polynomial two-minor identities and specialization to basis vectors and their pairwise sums imply each is scalar. Thus the original matrix space has one common physical row. This is an elementary alternative to a rank-one-locus classification.

The polynomial obstruction and this compression guard have been independently reviewed analytically. Formal integration of the complete moving branch remains outstanding.
