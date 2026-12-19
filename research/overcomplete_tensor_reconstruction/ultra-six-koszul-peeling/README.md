# Two-sided Koszul rank-drop reconstruction for square three-slice tensors

**Theorem.** Over characteristic zero let \(k\ge12\), \(n=4k-1\), and \(r=5k-1\). A generic sum of \(r\) rank-one terms of format \(3\times n\times n\) has rank exactly \(r\). It has a unique minimal decomposition and can be reconstructed by deterministic polynomial-time exact algebraic operations. Its rank-one removals that decrease the first Koszul flattening rank by two are **exactly its original summands**. This gains one square size beyond the \(n\ge4k\) endpoint; the method is different from the earlier commuting-extension algorithm. The [small-k refinement](SMALL-K.md) gives the same statement for all \(k\ge4\). It does not reach general square rank near \(3n/2\).

## Koszul pairing and the rank-drop test

Use \(A\) of dimension three, with a volume form, and \(B,C\) of dimension \(n\). Write \(T=\sum_i a_i\otimes b_i\otimes c_i\). Put \(F=K(T)\), where the Koszul image order is \(A^*\otimes B\) and its row-space order is \(A^*\otimes C\). Each rank-one term contributes rank two with column and row planes \(a_i^\perp\otimes b_i\) and \(a_i^\perp\otimes c_i\). Both collections are direct generically. A witness for each side uses three independent \(a_i\)'s per two-coordinate block with factor columns \(e_1,e_2,e_1+e_2\); a relation in the three planes would require a vector common to three independent annihilator planes. Remaining one or two terms use independent coordinates. This works since \(2r\le3n\), and generic openness gives simultaneous directness. Thus the rank of \(F\) is \(2r\) and certifies tensor rank \(r\).

Let \(I,J\) be its observed column and row spaces. The induced nonsingular map \(J^*\to I\) has an inverse, defining an observable pairing \(\Phi:I\times J\to K\). In the direct-sum plane coordinates the pairing is a block sum of nonsingular alternating forms, one per summand, with nonzero scale factors. For a candidate projective triple \((a,b,c)\), a scalar multiple of its rank-one tensor decreases the flattening rank by two if and only if
\[
 a^\perp\otimes b\subseteq I,\quad a^\perp\otimes c\subseteq J,
 \quad
 \Phi(\lambda\otimes b,\mu\otimes c)\text{ on }a^\perp
 \text{ is alternating and nonzero}.
\]
Indeed rank drop by two requires rank additivity with the residual, whose image and row space then contain the respective summand planes. Conversely pass to the induced invertible matrix \(F:J^*\to I\). Write the candidate rank-two matrix as \(XHV^{\mathsf T}\), where \(X,V\) embed the respective planes in the same \(a^\perp\) coordinates and \(H\) is nonsingular alternating. The rank update has a two-dimensional kernel precisely when \(V^{\mathsf T}F^{-1}X\) is the corresponding nonzero multiple of \(H^{-1}\). This is precisely the test; it also determines the update scalar uniquely.

## Label-space coordinates for a candidate

Let \(K_B\subset K^r\) be the \(k\)-dimensional kernel of the factor matrix with columns \(b_i\). Analogously define \(K_C\). For any candidate \(a\), choose \(A\)-coordinates with \(a=e_3\) and use first two covectors as its annihilator basis. Write \(a_i=(x_i,y_i,z_i)\). For \(b\) satisfying the column-plane condition, unique preimages in the direct sum of label planes have, on label \(i\), columns
\[
 L_i=\begin{bmatrix}u_i&s_i\\v_i&t_i\\w_i&p_i\end{bmatrix}
\]
annihilated by \(a_i\). The two output columns must be the same \(b\) in the respective first and second slot, with zero in the other slots. Thus the following five label rows all belong to \(K_B\):
\[
 u-t,\ v,\ w,\ s,\ p .
\]
Arrange these as the columns of \(D\in K^{r\times5}\). If \(a\ne a_i\) for every \(i\), the two equations \(a_i^{\mathsf T}L_i=0\) determine \(u_i,t_i\) using \(u_i-t_i\) exactly when
\[
 (x_iy_i,\ y_i^2,\ y_iz_i,\ -x_i^2,\ -x_iz_i)\cdot D_i=0 .
\]
Thus any \(D_i\) in the indicated four-dimensional hyperplane is equivalent linearly to an arbitrary map \(L_i:a^\perp\to a_i^\perp\). With the five columns in \(K_B\) it produces a candidate \(b\), and \(b=0\) implies \(D=0\) by directness of the plane collection. All statements apply likewise to \(K_C\) with an independent array \(E\) and maps \(L'_i\).

## Excluding all unplanted directions

Assume generic \(a_i\)'s, so no six lie on a conic (including reducible conics). This includes distinct points. The next dimension counts are uniform for every candidate \(a\) outside these points: work on any of three affine \(a\)-charts with an invertible linear change sending \(a\) to \(e_3\).

First exclude every nonzero \(D\) with rank \(h<5\). Its row span \(H\subset K^5\) has dimension \(h\) and costs \(h(5-h)\) parameters. Pick a nonzero vector in \(H\); it defines a nonzero conic in the five displayed monomials. Consequently at most five labels can impose no restriction at all on \(H\); all others restrict each row to dimension \(h-1\). After projectivizing \(D\), the parameter count is at most \(h(5-h)+r(h-1)+5-1\). The containing \(k\)-plane \(K_B\) has at most \((k-h)(r-k)\) parameters after fixing \(D\). Relative to the full \(\operatorname{Gr}(k,r)\) this gives a loss of at least \((5-h)(k-h)-5\), which is at least three for \(1\le h<5\) and \(k\ge12\). Even after varying \(a\) in dimension two, no such \(D\) occurs for generic \(K_B\). The same holds for \(E,K_C\). The incidence counts are dimension bounds on constructible sets, so images of strictly lower dimension can be excluded by Zariski open conditions.

For rank-five \(D,E\), fix \(a\) and first vary their rows with just the separate four-dimensional conditions. Projectively each costs \(4r-1\) parameters. Adding a containing \(K_B\) uses \((k-5)(r-k)\) dimensions; the sum is exactly \(k(r-k)\) since \(r=5k-1\). The same holds on the other side. Now require the observed pairing on the candidate planes to be alternating. In label coordinates this gives the three vanishing entries of the symmetric part of
\[
 \sum_i L_i^{\mathsf T} J_i L'_i,
\]
where each \(J_i\) is the fixed invertible alternating form on the two-dimensional \(a_i^\perp\). The formula treats the column vectors \(b_i,c_i\) as actual chosen factor columns; the inverse pairing on direct-sum label coordinates depends only on the \(a_i\) and incorporates any chosen term scalings through those coordinates. If one \(L_i\) is invertible between its two planes, varying the corresponding \(L'_i\) gives three independent linear equations. If all \(L_i\) are singular, that already imposes one equation in each row's independent four-dimensional space, hence codimension \(r\). In either case the cost is at least three, also after projectivizing and restricting to rank-five arrays. The additional two parameters of \(a\) cannot compensate. For generic factor kernels the projected incidence therefore has no unplanted direction. This even excludes unplanted pairs for which the candidate pairing is zero.

## Planted directions and polynomial-time extraction

For each planted \(a=a_i\), the column-plane incidence kernel has dimension exactly one generically, and similarly for the row-plane incidence. To witness this, let \(K_B\) be spanned by disjoint constant-one indicator columns on \(k-1\) groups of five labels and one group of four containing \(i\). For any candidate preimage, the five coordinates \(D_i\) are constant within each group. The corresponding conic on a five-group passes through the five group points and \(a_i\), so is zero. In the own group, at \(a_i=e_3\) the two annihilation conditions force \(w_i=p_i=0\). Its conic is thus singular at \(a_i\) and passes through the other three group points. These lie on three distinct lines through \(a_i\), impossible for a nonzero singular conic. Thus \(D=0\) also on the own group. All remaining nonzero preimage coordinates must be scalar identity on label \(i\) and zero elsewhere. The plane collection is direct at this witness, since every constant correction covector on a group would have to vanish at all its spanning points. One-dimensionality is an open rank condition. Using a different witness to establish each open condition is legitimate since the factor parameter space is irreducible.

To reconstruct, on an affine chart for \(a\) form the annihilator-plane membership matrices for \(I,J\), each of size \(2(3n-2r)\)-by-\(n\). Here \(2(3n-2r)=n-1\). The signed maximal minors give a polynomial kernel vector of degree at most \(n-1\) on each side. At a planted direction both vectors are nonzero and span the desired lines. Compute the three bivariate equations for alternation of the paired \(2\)-by-\(2\) matrix and require the off-diagonal entry to be nonzero. That inequality automatically excludes directions with a zero cofactor vector. We proved this open zero set is exactly a subset of the \(r\) planted directions.

Its polynomials have degree \(O(n)\). Remove all common curve factors supported on the excluded off-diagonal zero set by gcd and exact division (preserving the equations on the open chart). Any common curve factor must be supported there since the desired set is finite. If the inequality polynomial is identically zero the chart is empty. Compute a pair of coprime combinations if needed, by the same polynomially bounded gcd tests and resultant procedure as in the [rectangular result](../ultra-six-rectangular-reconstruction/README.md#3-deterministic-reconstruction-without-enumerating-minors), and filter the algebraic candidates by the original equations and inequality. This is deterministic polynomial time in exact field operations with univariate algebraic roots as outputs. Recover the actual scalars by a linear solve; distinct summand lines are independent because they have disjoint column planes in the direct Koszul image. Finally every rank-\(r\) decomposition must decrease the Koszul rank by two when any one term is removed, so there is no other minimal decomposition.

## Replay

From this directory:

    c++ -O3 -std=c++17 ../ultra-six-rectangular-reconstruction/projective.cpp -o projective.run
    python3 -B verify.py projective.run | diff -u results.json -
    shasum -a 256 -c SHA256SUMS

The executable scans the entire finite projective plane on each side and finds the kernel bases. The Python verifier exhausts every pair in the projectivized product of the two kernels at each shared direction, assembles the observable inverse pairing, checks the alternating condition, determines each update scalar without the planted factors, and replays all 26,631 coefficients across five exact prime-field cases. It checks the recovered projective factors against the planted factors separately and verifies one actual rank-two removal per case. The finite-field replay does not substitute for the genericity dimension argument or implement a general bivariate resultant library.
