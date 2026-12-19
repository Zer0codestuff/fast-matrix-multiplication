# Exact three-slice recovery at 5n/4

For \(n=4k\) and \(k\ge2\), a generic rank-\(5k\) tensor of format \(3\times n\times n\) can be reconstructed by exact linear algebra and one factorization of a homogeneous polynomial in three variables. There are at most two candidate commuting extensions, and the algorithm tests both. Unlike the [strict-interior theorem](README.md), no generic uniqueness claim is made here. Exact integer-input examples at \(n=8,12,16\) all reject the alternative extension. This result does not cover ranks above \(5n/4\), nor the rank of the full ordinary multiplication tensor.

## New determinant chart

Use the paired spaces \(C_L,C_R\) and the bilinear forms \(G_1,G_2,G_3\) of the main proof. Their dimensions are now \(2k\). In adapted bases the observed ternary matrix has form

    G(c) = c1 G1+c2 G2+c3 G3 = [ 0   X(c) ].
                               [ Y(c) Z(c) ]

It follows that \(\det G(c)\) is a nonzero constant times \(\det X(c)\det Y(c)\), with both factors of degree \(k\). The choice of bases only multiplies the determinant by a scalar. Generically the two factors are absolutely irreducible and distinct; the proof appears below.

Factor the observed determinant, then restrict each factor to a generic projective line, with affine parameter \(t\), avoiding infinity as a root. Both restrictions have degree \(k\), are squarefree and have no common root. At a root of \(\det Y\), the \(X\) block is invertible, and the kernel of \(G(t)\) is a line inside the unknown \(H_L\). The rank is \(2k-1\), since a matrix of rank at most \(2k-2\) has all cofactors zero and cannot have a simple determinant root. The \(k\) kernel lines over this pencil span \(H_L\): they are the eigenlines of a square pencil \(Y_0+tY_1\) whose leading matrix is invertible and whose eigenvalues are distinct.

Recover their span without computing roots. The corresponding nonzero columns of \(\operatorname{adj}G(t)\) lie in these null lines. Reduce each entry modulo the candidate degree-\(k\) factor on the line. The span of all coefficient columns equals the span of their values at its \(k\) distinct roots, by polynomial interpolation of those columns. That span is \(H_L\) for the right factor assignment. For either assignment pass the resulting \(k\)-plane to the exact completion and commutation checks. At least the planted assignment succeeds and gives the minimal decomposition via its simple spectrum.

## Genericity of the determinant factors

In the diagonal coordinates the hidden frame \(H\) and the dual hidden frame \(J\) can be independently chosen subject to a nonsingular pairing; the visible space is \(J^\perp\). The excess left quotient \(K_L\) is the space of triples satisfying the second-degree relation (1) of the main proof modulo \(H+xH+yH\); it depends only on \(H,x,y\). Similarly the excess right quotient is obtained with \(J\). This does not require the two frames to be orthogonal: the projection changes \(x\) and \(y\) only by a hidden term, and those terms disappear in the quotient. In the adapted column and row bases, the formulas
\((a,b)=((u,v),(w,z))\) and \((\alpha,\beta)=((z',-w'),(-v',u'))\)
show that the three top-right blocks in \(G\) are the coordinate projections of \(K_L\), up to signs and fixed changes of basis. The bottom-left blocks give the same construction from \(K_R\) by transposition. Thus the two determinant factors can be analyzed independently on the two hidden frames.

Here is a witness for irreducibility of the left factor. Start with the even exponents, \(H=\langle 1,t^2,\ldots,t^{2k-2}\rangle\), \(x=t^{2k}\), \(y=t^{2k+1}\). The six moment groups have \(5k+1\) different monomial exponents as in the main proof. Add one relation by evaluating at sufficiently many roots of

    p(t)=t^(6k)+t^(4k)+t^(4k+1)+a,

where \(a\ne0\) is rational outside the finite repeated-root exceptional set. Among all \(6k\) distinct roots, the evaluation matrix on the \(5k+1\) moment monomials has rank \(5k\): a polynomial in that span of degree at most \(6k\) vanishes there if and only if it is a scalar multiple of \(p\). Choose any \(5k\) independent evaluation rows. The only relation in this list of distinct monomials is now the displayed one. Before collapsing duplicated exponents the moment map has the \(k-1\) shift relations of the main proof and this one additional relation. No combination of them lives solely in \(H+xH+yH\).

The cross block therefore has \(k-1\) columns \(\lambda e_{j+1}-\mu e_j\) for \(0\le j<k-1\), and last column \((\lambda+\nu)e_0+\mu e_{k-1}\), after signs are absorbed in the three coordinates. Its determinant is a nonzero scalar times a polynomial of the form

    ± μ^k ± λ^(k−1)(λ+ν).

This is absolutely irreducible for \(k\ge2\): it is linear in \(\nu\), and its coefficient of \(\nu\) is coprime to its constant term in the polynomial ring in \(\lambda,\mu\). Thus the left factor is irreducible on a nonempty open set (reducibility of forms of fixed degree is closed). Swap left and right for the other factor.

For distinctness, independently fix the right frame to be the \(k\) disjoint all-ones vectors on groups of five coordinates. The right factors then come from the \(k\) conics through each group's five \((x_i,y_i)\) points, and the right determinant is the product of their linear equations in second-degree coefficient variables after eliminating the lower moments. For generic points these linear equations are nonzero and pairwise distinct. One way to see nonempty openness for these conics is to vary each disjoint group's five points independently on different nonsingular conics; at five general points no other conic through them exists and arbitrary nonproportional leading quadratic parts can be chosen. The left absolute irreducibility condition is unaffected by fixing this right frame. Its open set intersects the just-described nonempty open set in the independent left-frame and point parameters. Perfect pairing with the fixed right frame is also a nonempty open condition there. Since \(k\ge2\), the irreducible left factor cannot share a component with that product of linear factors. This witnesses that distinctness is generic. All other rank conditions hold on the same resulting nonempty open set. A general line then meets the two distinct irreducible curves transversally away from their intersections; this is precisely the squarefree, coprime pencil condition used in recovery.

## The small defective case

For \(n=4,k=1\), do not assert the two-factor chart. With a one-dimensional hidden frame, the left and right moment relations are both the conic through the same five diagonal points. The factors need not split into distinct parts. The known rank-five \(3\times4\times4\) case is [secant-defective](https://arxiv.org/pdf/1103.2696) and does not have generic unique recovery. In the saved exact fixture, \(C_L\) is two-dimensional. Along its projective line of candidate hidden directions, the completion is rational and the two matrices commute identically on a nonempty chart. The usual \(2\times2\) pivot denominator has degree at most two, and clearing its square makes every commutator entry degree at most four. The [small replay](rank-five.json) checks five distinct admissible parameters, proving the identity, and verifies a squarefree characteristic polynomial at one of them. Consequently an open subset gives distinct rank-five decompositions of this fixture, not a numerically inferred family.

## Exact replay and scope

    python3 -B endpoint.py
    python3 -B endpoint_k1.py

The endpoint replay takes the two polynomial factors from a planted witness but verifies their product as a full ternary polynomial identity by a grid before using them. It then uses only their coefficients and the observed slices to reconstruct, checks all \(1,392\) tensor coefficients, and explicitly rejects the alternative in three examples. A general-purpose absolute polynomial factorizer is not bundled. The generic theorem treats factorization as an algebraic step; the main interior theorem needs no such step.
