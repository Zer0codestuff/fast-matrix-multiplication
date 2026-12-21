# Exact subrank of six-by-six matrix multiplication

**Theorem.** Over every field, one ordinary six-by-six matrix multiplication recovers at most 18 independent scalar products by linear encoding and readout, and 18 are attainable. In other words, \(Q(6,6,6)=18\).

This is exact subrank, not the bilinear rank of carrying out the full matrix multiplication. The lower witness is Wanless's 18-cell Blackburn partial Latin square, not a new construction. The upper bound permits arbitrary linear maps, not just coordinate selection.

## 1. Tight supports

Suppose there is a 19-label restriction. Deleting labels would produce one from any larger restriction, so it suffices to exclude 19. Write the three families as \(X_i:B\to A,\ Y_i:C\to B,\ Z_i:A\to C\), where \(A,B,C\) have dimension six and \(\operatorname{tr}(X_iY_jZ_k)=\mathbf1_{i=j=k}\). Each family has dimension 19; its label functions are the coordinates in the given basis. Put
\[
 f(D)=\dim\{X\in\mathcal X:\operatorname{im}X\subseteq D\}.
\]
All statements about \(f\) below also apply after rotating and simultaneously transposing and reversing the trace.

We recall the support argument, including the input bounds used here. For \(T=\sum_i Z_iD\), \(d=\dim D,\ t=\dim T\), one has \(f(D)\le Q(d,6,t)\). Select \(f(D)\) original label functions whose restrictions to the supported space are a basis and replace its \(X\)'s by their dual basis. Keep the original \(Y,Z\) at the same selected labels and restrict \(Y\) to \(T\), \(Z\) to \(D\). The composition on \(C\) has image in \(T\), so its trace equals the trace on \(T\). This preserves all ordered diagonal equations.

Adjoin the \(Z_iD\) into \(T\) one at a time. If the dimension grows by \(h>0\) at a step, let \(D'\) be the kernel of \(Z_i:D\to C/T_{\rm old}\). Let \(u=f(D)-f(D')\) and let \(v\) be the loss in the dimension of the \(Y\)'s vanishing on \(T_{\rm old}\). Then \(u+v\le6h+1\): the induced measurements of \(X\) and \(Y\) are subspaces of a perfect trace pairing through an \(h\)-space and have dimensions \(u,v\). The pairing on them has rank at most one by the fixed \(Z_i\) trace equation. A sub-pairing of a perfect \(6h\)-dimensional pairing has rank at least \(u+v-6h\). Zero-growth steps cost nothing. This is the projection-loss argument of [Vengrovski, Lemma 3](https://hexagonmath.org/2612.04595v1).

If \(f(D)>4d\) at a smallest counterexample, every growth step has \(u\ge4h+1\), hence \(v\le2h\). The support bound implies \(t\ge5\) because \(f(D)\le dt\), but then \(19-2t\le6(6-t)\) fails. Thus all six oriented support functions are bounded by \(4d\). If \(f(D)>3d+1\) at a smallest counterexample, we instead get \(u\ge3h+1\), \(v\le3h\). By transposition, the space of \(Y\)'s vanishing on \(T\) has dimension at most \(4(6-t)\), so \(19-3t\le4(6-t)\) requires \(t\le5\). The rectangular integer bound in [Vengrovski, (2)](https://hexagonmath.org/2612.04515v1) gives
\[
 Q(d,6,5)\ \le\ (5,7,10,13,16,18)_d\qquad(1\le d\le6).
\]
Each bound is below \(3d+2\). This contradicts support compression and establishes \(f(D)\le3d+1\) in every orientation.

Call a support tight if \(f(D)=3d+1\). The full space is tight. Supermodularity implies that the intersection of two tight supports is tight and nonzero: the two supported matrix spaces intersect on the intersection, and their sum is supported on the sum. If the intersection were zero, the upper bound on the sum would be one too small. Otherwise both the intersection and the sum must attain their upper bounds. There is therefore a unique least tight support for each orientation.

Let \(D\) be the least tight support for \(X\). In the projection-loss argument every smaller \(D'\subsetneq D\) has \(f(D')\le3\dim D'\); thus \(v\le3h\) and the dimension of \(Y\)'s killing \(T\) is at least \(19-3t\). In particular \(t\ne6\). That dimension is at most \(3(6-t)+1\), by the transposed support bound, so the annihilator of \(T\) is tight for \(Y^{\mathsf T}\). From \(f(D)=3d+1\le dt\) we get \(t\ge4\). The least tight support of \(Y^{\mathsf T}\) therefore has dimension at most two. These pairs of orientations are mutual under reversal, so all least tight supports have dimension at most two. If \(d=2\), then \(f(D)=7>Q(2,6,4)\), since (2) gives \(Q(2,6,4)\le6\). In that case \(t=5\), and the opposite least tight support is a line.

Consequently each of the pairs \((X,Y^{\mathsf T}), (Y,Z^{\mathsf T}), (Z,X^{\mathsf T})\) has a full image line in at least one member. Here a full image line means that the supported matrix space has dimension four.

## 2. The four labels of a full image line

Suppose \(Ka\subset A\) is a full image line of \(X\). Its supported space consists of the \(a\beta\) for \(\beta\) in a four-dimensional \(L\subset B^*\). Let \(I\) be the union of the label supports of this space, \(m=|I|\), and \(T_C=\sum_j K Z_j a\), \(t=\dim T_C\). For each \(i\in I\), choose \(\beta'_i\in L\) with \(x_i(a\beta'_i)\ne0\). The matrix \((\beta'_i Y_i Z_j a)_{i,j\in I}\) is diagonal with nonzero diagonal. Hence \(m\le t\). On \(L\times T_C\) the measurements of \(Y\) see exactly the \(m\) label functions of \(I\), because
\[
 \beta Y Z_j a=x_j(a\beta)y_j(Y).
\]
Measuring the \(L\)-rows of \(Y\) on all of \(C\) has rank at least \(19-7=12\), as its kernel has image in \(B_0=L^\perp\) of dimension two. The same rank is at most \(m+4(6-t)\le24-3t\). Hence \(t=m=4\).

The supported space of \(X\) is exactly the span of the four original \(X_i=a\beta_i\) for \(i\in I\), with \((\beta_i)\) a basis of \(L\). Write \(c_i=Z_i a\). These are a basis of \(T_C\), and \(Z_j a=0\) for all \(j\notin I\): the four tests \(\beta'_iY_i\) kill \(Z_j a\) and form a dual basis up to scaling on \(T_C\). The \(L\times T_C\) block of \(Y\) is diagonal, with \(\beta_i Y c_j=\delta_{ij}y_i(Y)\). On the whole of \(T_C\), the possible restrictions of \(Y\) have dimension at least \(19-7=12\) by the transposed support bound. They consequently fill the entire twelve-dimensional space given by that diagonal condition, including all of \(\operatorname{Hom}(T_C,B_0)\). These facts also hold in every rotated or transposed orientation.

We use two consequences. If \(Y\) also has a full image line \(Kb\), then \(b\in B_0\). Otherwise the projection of \(b\gamma|_{T_C}\) to \(B/B_0\) must be diagonal with nonzero fixed left factor \(b\bmod B_0\). The allowed right factors on \(T_C\) then span at most a line. Allowing two further coordinates off \(T_C\) gives at most three dimensions, contradicting fullness. Moreover, the packets of \(Ka\) and \(Kb\) are disjoint: all \(X_i=a\beta_i\) in the first packet kill \(b\), and the second packet consists exactly of the labels for which \(X_i b\ne0\).

## 3. Three cyclically oriented lines

Choose one full line from each of the three pairs at the end of §1. If all three are in the untransposed families, write their vectors \(a,b,c\). If they are all transposed, reverse the trace and use the same argument. Their packets \(I,J,K\) are pairwise disjoint by §2.

For example, the line \(Kc\) of \(Z\) gives a four-space \(T_B\subset B\) and a two-space \(A_0\subset A\) such that \(X_i(T_B)\subseteq A_0\) outside \(K\), and \(a\in A_0\) by the first consequence in §2. The line \(Kb\) of \(Y\) gives four independent \(X_i b\) for \(i\in J\). Since \(J\cap K=\varnothing\), these would all lie in \(A_0\) if \(b\in T_B\). It follows that \(b\notin T_B\). Rotate to obtain the corresponding facts in the other two families.

On the remaining seven labels, \(Z\) kills \(a\), \(X\) kills \(b\), and \(Y\) kills \(c\). Quotient these three physical lines. Each new space has dimension five and the trace equations persist, since each composition kills the removed line before quotienting. In these quotients each matrix maps a fixed hyperplane in its domain into a fixed line in its codomain. For example, the new \(X\) maps the image of \(T_B\) to \(A_0/Ka\). Write
\[
 X=l_A r_X+u_X t_B,\quad Y=l_B r_Y+u_Yt_C,\quad Z=l_Cr_Z+u_Z t_A
\]
where the \(l\)'s span the fixed lines and the \(t\)'s kill the fixed hyperplanes. The choice of the two terms in each family can be made linear by choosing a linear preimage for a basis of matrices.

In each of the eight expanded cyclic traces, two adjacent choices have the same type. Two adjacent first terms contribute a fixed linear factor such as \(r_X(l_B)\); two adjacent second terms contribute one such as \(t_B(u_Y)\). Thus the trilinear form vanishes if all six of these scalar linear functions are set to zero in their respective banks. A diagonal of length seven cannot do that. In general, if a diagonal of length \(m\) vanishes on a product of subspaces of codimensions \(r_X,r_Y,r_Z\), then \(m\le r_X+r_Y+r_Z\): after passing to an infinite extension, a generic vector in the first subspace is nonzero in at least \(m-r_X\) coordinates. Coordinatewise multiplication by it maps the second subspace to a space of dimension at least \(m-r_X-r_Y\), which must annihilate the third subspace. Here the sum of the codimensions is at most six.

## 4. Mixed orientations

Cyclic rotation and transposed reversal put every mixed choice in the form of an image line \(Ka\) of \(X\), an image line \(Kb\) of \(Y\), and an image line \(K\beta\subset B^*\) of \(X^{\mathsf T}\). Write their packets as \(I,J,K'\), respectively. We retain \(T_C,B_0\) from \(Ka\) as in §2. Thus \(b\in B_0\) and \(I\cap J=\varnothing\). The transposed \(X\) line says that \(\beta Y_j\) is nonzero exactly for \(j\in K'\), and its four values are independent. Also \(I\cap K'\) has at most one element: the two supported spaces of \(X\) intersect inside the line spanned by \(a\beta\).

The covector \(\beta\) does not annihilate \(B_0\). If it did, it would be in \(L\), and the diagonal restriction on \(L\times T_C\) would make \(\beta Y|_{T_C}\) depend on at most the one label in \(I\cap K'\). But restricting the four-dimensional row space \(\beta\mathcal Y\subset C^*\) to \(T_C\) can lose at most \(6-4=2\) dimensions. Since \(\beta\) is nonzero on \(B_0\), the arbitrary \(\operatorname{Hom}(T_C,B_0)\) bank in §2 makes \(\beta\mathcal Y\to T_C^*\) surjective. Thus
\[
 C=C_1\oplus T_C,\qquad C_1=\bigcap_{Y\in\mathcal Y}\ker(\beta Y),\quad\dim C_1=2.
\]

If \(\beta(b)=0\), then \(J\cap K'=\varnothing\): the \(X_i\) at \(K'\) factor through \(\beta\), and would therefore kill \(b\). Delete \(I\cup J\cup K'\), leaving at least seven labels. On those labels \(Z\) kills \(a\), \(X\) kills \(b\), and \(Y\) takes values in \(\ker\beta\). Pass to \(A/Ka\) and \(\ker\beta/Kb\). Now \(Y\) kills \(T_C\), because its values there were in \(B_0\cap\ker\beta=Kb\). This gives a restriction from shape \((5,4,2)\), using \(C_1\) for the last physical space. The rectangular bound gives \(Q(5,4,2)\le6\).

If \(\beta(b)\ne0\), then \(J=K'\): every \(X_i\) in \(K'\) is nonzero at \(b\), and both packets have size four. There are eleven labels outside \(I\cup J\). Work on \(A/Ka\) and \(B'=\ker\beta\). Write the \(Y_i\) at \(J\) as \(b\gamma_i\); \(\beta Y_i=\beta(b)\gamma_i\), so the common annihilator of the \(\gamma_i\)'s is \(C_1\). Applying §2 to \(Kb\) gives a four-space \(T_A=\operatorname{span}_{i\in J}X_i b\) such that \(Z_i(T_A)\subseteq C_1\) outside \(J\). We have \(a\notin T_A\), since otherwise the four \(Z_i a\) at \(I\) would lie in \(C_1\) rather than spanning \(T_C\).

Use the direct sum \(C=C_1\oplus T_C\) in the trace of the residual. The \(C_1\)-part is ordinary multiplication of shape \((5,5,2)\). For the other part, \(Y(T_C)\subseteq B_0\cap B'\), a fixed line spanned by \(u\), and the projection of \(Z\) to \(T_C\) kills the image of \(T_A\), a hyperplane in \(A/Ka\). Take a fixed nonzero \(\psi\) killing that hyperplane. The \(T_C\)-part of the trace is a multiple of the one fixed linear function \(\psi(Xu)\) of \(X\). Set it to zero. The remaining \(X\) subspace has dimension at least ten; take a basis dual to the restrictions of ten independent label functions, and keep the corresponding original \(Y,Z\) labels. This gives ten diagonal labels in shape \((5,5,2)\), contrary to \(Q(5,5,2)\le6\).

The eight choices of one line from each pair are covered. This excludes 19.

## Sources and replay

[Wanless, *Blackburn partial Latin squares*, equation (1)](https://users.monash.edu.au/~iwanless/papers/BlackburnPLS.pdf) supplies the coordinate lower bound. The most relevant current primary papers are [Vengrovski's rectangular bound and equality argument](https://hexagonmath.org/2612.04515v1) and [his side-five proof](https://hexagonmath.org/2612.04595v1). The latter settles five, not six. [Kopparty–Moshkovitz–Zuiddam](https://arxiv.org/abs/2002.09472) give the higher border-subrank result, a different notion. The Dec. 21, 2026 search and recheck across arXiv, GitHub, Hexagon and 2025–2026 primary work found no exact side-six upper bound of 18. This is a scoped prior-art comparison. Support compression with the improved six-square bound of 19 was recorded in the companion note; the four-label analysis and the two trace reductions above close the remaining case.

Run the standalone replay with:

    shasum -a 256 -c SHA256SUMS
    set -o pipefail; python3 -B verify.py | cmp - verified.json

The replay checks the sourced rectangular inputs arithmetically, the exact 18-label witness and the algebraic residual identities in coefficient bases over the integers. The proof excludes 19 over every field; the replay does not infer that exclusion from a finite-field search.
