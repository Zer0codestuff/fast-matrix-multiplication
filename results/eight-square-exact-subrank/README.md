# Exact subrank of eight-by-eight matrix multiplication

**Theorem.** Over every field, \(Q(8,8,8)=32\). Here \(Q\) is exact subrank: a single ordinary matrix multiplication recovers at most 32 independent scalar products by arbitrary linear encoding and readout. This is not a bound on the number of scalar products needed to perform the matrix multiplication.

Wanless reproduces Blackburn's 32-label coordinate witness in equation (1) of [his paper](https://users.monash.edu.au/~iwanless/papers/BlackburnPLS.pdf). We rule out 33 labels with arbitrary linear maps. This requires handling a two-dimensional support on *both* sides of an opposite pair, a case that does not arise in the six-square proof.

## 1. Support estimates

For the upper bound we may extend the field to its algebraic closure. A native witness there keeps every trace identity. Assume a 33-label trace witness, with \(X_i:B\to A,\ Y_i:C\to B,\ Z_i:A\to C\), where \(A,B,C\) are eight-dimensional and \(\operatorname{tr}(X_iY_jZ_k)=\mathbf1_{i=j=k}\). A larger witness would give 33 by deleting labels. Each family is independent; write \(x_i,y_i,z_i\) for its label functions. Let \(f_X(D)\) denote the dimension of the \(X\)'s supported in the image space \(D\subset A\). Use the analogous functions under all rotations and transposed reversal.

Two operations from the six-square argument are useful. First, for \(T=\sum_i Z_iD\), \(d=\dim D,\ t=\dim T\),
\[
 f_X(D)\le Q(d,8,t).
\]
Select \(f_X(D)\) original label functions whose restrictions to the supported space are a basis, use their dual basis for the supported \(X\)'s, and keep the same original \(Y,Z\) labels. Their composition has image in \(T\), so replacing \(A,C\) by \(D,T\) preserves the trace. The same basis selection shows that imposing \(s\) linear conditions in any one family loses at most \(s\) labels of a diagonal. This can be done successively in different banks.

Second, adjoin \(Z_iD\) to \(T_{\rm old}\) one at a time. If its dimension grows by \(h>0\), let \(D'\) be the kernel of \(Z_i:D\to C/T_{\rm old}\). Put \(u=f_X(D)-f_X(D')\) and let \(v\) be the loss of dimension among \(Y\)'s killing \(T_{\rm old}\). The induced trace pairing of their measurement spaces through the \(h\)-dimensional image has rank at most one by the fixed label \(Z_i\). Its rank is at least \(u+v-8h\), the lower bound for subspaces of a perfect pairing. Thus \(u+v\le 8h+1\); zero-growth steps lose nothing. This is [Vengrovski's projection-loss estimate](https://hexagonmath.org/2612.04595v1).

The rectangular bound used below is [Vengrovski (2)](https://hexagonmath.org/2612.04515v1), in all three orientations:
\[
 (a+1)Q(a,b,c)\le b j(j+1)+c(a+1-j)(a-j),\qquad 0\le j\le a.
\]
Its integer caps at the relevant arguments are
\[
\begin{array}{c|rrrrrrrr}
d&1&2&3&4&5&6&7&8\\ \hline
Q(d,8,6)&6&9&13&16&20&24&25&27\\
Q(d,8,7)&7&10&14&18&22&25&29&32 .
\end{array}
\]
The table lists upper bounds, not asserted exact values. Also \(Q(2,8,5)\le8,\ Q(3,8,5)\le11\), and \(Q(4,8,8)\le19\).

First \(f_X(D)\le5d+1\). Otherwise at a smallest counterexample every positive step has \(u\ge5h+1,\ v\le3h\). The support bound gives \(t\ge6\), since \(f_X(D)\le dt\). The surviving \(Y\)'s have dimension at least \(33-3t\), which is at most \(8(8-t)\); hence \(t\le6\). The first table row now contradicts \(f_X(D)>5d+1\).

Here is a general observation about a line \(Ka\) with supported space \(aL\), \(L\subset B^*\), \(\dim L=l\). Let \(I\) be its union of label supports, \(m=|I|\), and \(T_C=\sum_i K Z_i a\), \(t=\dim T_C\). Choose \(\beta'_i\in L\) with \(x_i(a\beta'_i)\ne0\) for each \(i\in I\). The matrix \((\beta'_iY_i Z_j a)_{i,j\in I}\) is diagonal and nonsingular; hence \(m\le t\). On \(L\times T_C\) the measurements of \(Y\) have rank exactly \(m\), since
\[
 \beta Y Z_j a=x_j(a\beta)y_j(Y).
\]
Thus the rank of the \(L\)-rows of \(Y\) on all of \(C\) is at most \(m+l(8-t)\).

If \(l=6\), then \(m\ge6\) and this upper bound is at most \(48-5t\le18\), whereas the kernel of measuring the \(L\)-rows has image in a two-space and dimension at most 11. The rank is at least 22. Thus every line has at most five supported dimensions. Now the same smallest-counterexample argument gives \(f_X(D)\le5d\): the projection estimate and \(t\le6\) are unchanged, and \(Q(d,8,6)\le5d\) for \(d\ge2\).

We need two sharper bounds. When \(d=3\) and \(f_X(D)\ge15\), every step has \(u\ge5h,\ v\le4h\). The surviving \(Y\)'s give \(33-4t\le5(8-t)\), so \(t\le7\), and the second table row contradicts \(f_X(D)\ge15\). When \(d=5\) and \(f_X(D)\ge24\), the smaller-dimensional caps \(5,10,14,19\), with zero at dimension zero, imply \(u\ge4h+1,\ v\le4h\) for all \(1\le h\le5\). Then \(t\ne8\) since some \(Y\) would survive killing all of \(C\). The second table row again contradicts \(f_X(D)\ge24\). In particular the four caps for \(d=2,3,4,5\) are \(10,14,19,23\).

## 2. Each opposite pair has a full line

A full line means five supported dimensions. Suppose \(X\) and \(Y^{\mathsf T}\) both lack full lines. In either family choose a least-dimensional \(D\) with \(f(D)\ge4d+1\), which exists because \(33=4\cdot8+1\). Every positive step has \(u\ge4h+1,\ v\le4h\). Hence \(5\le t\le7\) and the opposite support \(T^\perp\) has at least \(33-4t=4(8-t)+1\) supported dimensions. Thus its least possible dimension is at most three. If that least dimension is two or three, the bounds \(Q(2,8,5)\le8,\ Q(3,8,5)\le11\) force its corresponding \(t\ge6\). No \(t=7\) can occur in either orientation, since it would yield an opposite full line. Applying this in both directions shows both least dimensions are two, with \(t=6\).

Take such a \(D\) for \(X\), put \(T=\sum_i Z_iD\), and write \(F=\mathcal X[D]\). Then \(\dim F=9\) by \(Q(2,8,6)\le9\). The space of \(Y\)'s killing \(T\) has dimension nine as well. It has dimension at least nine by projection loss. If its dimension were ten, the opposite two-space, of supported dimension ten, would be a least-dimensional counterexample with \(f\ge4d+1\); compression would require \(t\ge7\), and projection loss would give the forbidden opposite full line. Therefore \(Y|_T\) has a 24-dimensional image \(M\).

Every positive step loses exactly \(4h\), in any order, because the total loss is \(24=4t\). In particular, take \(Z_iD\) first when it has positive dimension. The trace pairing has rank at least
\[
 (4h+1)+4h-8h=1 .
\]
As a result, \(Z_i|_D\ne0\) if and only if \(x_i|_F\ne0\). Let \(I\) be this active index set and \(m=|I|\ge9\). The active \(Z_i|_D\) are independent in \(\operatorname{Hom}(D,T)\), by testing any relation at \(Y_i\) and an \(X\in F\) with \(x_i(X)\ne0\). The \(y_i\) for \(i\in I\) descend to independent coordinates on \(M\) by the same trace test. Put \(r=12-m\in[0,3]\), and let \(E\subset\operatorname{Hom}(T,D)\) be the trace annihilator of the active \(Z_i|_D\), of dimension \(r\).

There is a row covector \(\alpha\in D^*\) with \(\alpha F=B^*\), after extension to an infinite field if needed. To see this, use the compressed nine-label witness at \((2,8,6)\), which uses *all* of \(F\). For its shared two-dimensional physical space, generic first recovery times \(t_i,u_i\) satisfy \(t_i+u_i\le3\) by [Vengrovski, Lemma 3](https://hexagonmath.org/2612.04515v1). The two harmonic sums are bounded above by the two generic single-row or single-column measurement ranks. Their sum is at least \(9\cdot 3/2\), so those two integer ranks must sum to at least 14. The \(Z\) measurement is at most six, and the \(X\) measurement therefore reaches eight. All the preceding support estimates therefore apply over the chosen field.

Now set \(y_i=0\) for \(i\in I\). For each such \(Y\) and each \(X\in F\), \(XY|_T\in E\). Because \(\alpha F=B^*\), every row of \(Y|_T\) lies in the fixed \(\alpha E\subset T^*\) of dimension at most \(r\). Thus these \(Y\)'s kill a fixed \((6-r)\)-space. They are a \((33-m)\)-dimensional space in the original \(Y\) bank. The transposed support cap at \(2+r\) would have to be at least \(33-m=21+r\), contrary to the caps \(10,14,19,23\) at dimensions \(2,3,4,5\).

This proves that at least one member of each opposite pair \((X,Y^{\mathsf T}), (Y,Z^{\mathsf T}), (Z,X^{\mathsf T})\) has a full line.

## 3. The five labels on a full line

For a full line \(Ka\) of \(X\), reuse \(L,I,T_C\) of §1. Measuring the \(L\)-rows has rank at least \(33-14=19\), since the kernel has image in \(B_0=L^\perp\) of dimension three. The upper bound \(m+5(8-t)\le40-4t\) then gives \(t=m=5\). Exactly as in the nonsingular diagonal test of §1, the supported \(X\)-space is the span of the five original \(X_i=a\beta_i\) with \(i\in I\), and \(Z_i a\) is nonzero exactly for those labels. The \(c_i=Z_i a\), \(i\in I\), are a basis of \(T_C\); the dual tests kill all other \(Z_j a\) in that same space. Thus
\[
 \beta_iYc_j=\delta_{ij}y_i(Y)\quad(i,j\in I).
\]
On \(T_C\) the possible restrictions of \(Y\) lie in the 20-dimensional bank given by this diagonal condition. They have dimension at least 19 by the transposed support cap in dimension three. In particular, their intersection with \(\operatorname{Hom}(T_C,B_0)\) has codimension at most one there.

If \(Y\) also has a full line \(Kb\), then \(b\in B_0\): otherwise the diagonal condition bounds the restrictions of its row factors on \(T_C\) to dimension one, hence those row factors have dimension at most \(1+3<5\). The two five-label packets are disjoint since all \(X_i=a\beta_i\) in the first kill \(b\), and the second consists precisely of the labels with \(X_i b\ne0\).

## 4. Three cyclically oriented lines

If the choices from the three opposite pairs are all untransposed, write their lines as \(Ka,Kb,Kc\), with disjoint packets \(I,J,K\) by §3. If all choices are transposed, reverse the trace. The line of \(Z\) gives a five-space \(T_B\subset B\) and a three-space \(A_0\subset A\) such that \(X_i(T_B)\subset A_0\) for \(i\notin K\), and \(a\in A_0\). The five \(X_i b\) at \(J\) are independent, so \(b\notin T_B\) since \(J\cap K=\varnothing\). Rotate these facts.

On the remaining 18 labels, quotient the three lines: \(Z\) kills \(a\), \(X\) kills \(b\), and \(Y\) kills \(c\). This preserves the trace. Each new physical space has dimension seven, with a distinguished two-space given by \(A_0/Ka\) or its rotations, and a five-space given by the image of \(T_A,T_B,T_C\). Each matrix maps its domain five-space into the distinguished codomain two-space. Choose injective \(l_A:K^2\to A/Ka\) for this two-space and surjective \(t_A:A/Ka\to K^2\) killing the five-space, and similarly at \(B,C\). Write each matrix linearly as
\[
 X=l_A R_X+U_X t_B,\qquad Y=l_B R_Y+U_Yt_C,\qquad Z=l_C R_Z+U_Zt_A .
\]
Such a linear lift exists by choosing preimages of a basis. Put \(\Lambda_A=t_A l_A\), and let \(s_A=2-\operatorname{rank}\Lambda_A\). Let \(P_X=R_Xl_B\) and \(Q_X=t_AU_X\), with rotations.

Each of the eight trace summands has adjacent same-type choices. That pair contributes one matrix \(P\) or \(Q\), so the trace vanishes if all such matrices are zero. Choose the lift of \(X\) modulo the gauge \(R_X\mapsto R_X+M t_B,\ U_X\mapsto U_X-l_A M\); this changes \((P_X,Q_X)\) by \((M\Lambda_B,-\Lambda_A M)\). The kernel of this gauge map has dimension \(s_A s_B\), since \(M\) must vanish on \(\operatorname{im}\Lambda_B\) and land in \(\ker\Lambda_A\). Choose a complementary space for \((P_X,Q_X)\) of dimension \(4+s_A s_B\) and use a linear lift to that complement. The same can be done in each bank. If at most one \(\Lambda\) is zero, the sum of the dimensions of the three complementary spaces is at most \(12+2+2+1=17\).

If at least two \(\Lambda\)'s are zero, every mixed summand contains exactly one adjacent second-to-first transition, contributing the \(\Lambda\) at that junction. At most two mixed summands survive: there is at most one allowed junction and two choices for the third term. There are also two pure summands. For each surviving summand, setting the entries of one \(P\) or \(Q\) matrix to zero kills it. This takes at most \(4\cdot4=16\) linear functions.

A diagonal of length 18 cannot vanish on a product of subspaces with total codimension below 18. For a diagonal of length \(m\), after extension to an infinite field, a generic vector in the first subspace is nonzero in at least \(m-r_X\) positions if its codimension is \(r_X\). Coordinatewise multiplication maps the second subspace to dimension at least \(m-r_X-r_Y\). If the trace diagonal vanishes, that image must annihilate the third subspace of codimension \(r_Z\). Hence \(m\le r_X+r_Y+r_Z\), a contradiction in both cases above.

## 5. Mixed choices

Cyclic rotation and transposed reversal reduce all mixed choices to a full line \(Ka\) of \(X\), a full line \(Kb\) of \(Y\), and a full line \(K\beta\subset B^*\) of \(X^{\mathsf T}\). Write their packets \(I,J,K'\). Use \(T_C,B_0\) from \(Ka\). We have \(b\in B_0\) and \(I\cap J=\varnothing\). The \(X^{\mathsf T}\) line says that \(\beta Y_i\ne0\) exactly on \(K'\), with five independent rows there. The two \(X\) support spaces intersect inside \(K(a\beta)\), so \(|I\cap K'|\le1\).

If \(\beta\) killed \(B_0\), then \(\beta\in L\) and the diagonal restriction would force the row space \(\beta\mathcal Y|_{T_C}\) to depend on at most one label of \(I\cap K'\). It must have dimension at least two since the unrestricted space has dimension five and restriction loses at most three. Thus \(\beta\) is nonzero on \(B_0\). From the codimension-at-most-one statement in §3, \(\beta\mathcal Y|_{T_C}\) has dimension at least four. Set \(C_1=\bigcap_Y\ker(\beta Y)\), of dimension three. Then \(\dim(C_1\cap T_C)\le1\). Choose a complement \(C_2\) to \(T_C\) containing a complement to \(C_1\cap T_C\) in \(C_1\), so projection along \(C_2\) sends \(C_1\) into \(C_1\cap T_C\).

Write \(X_i=e_i\beta\), \(i\in K'\), and \(T_A'=\operatorname{span}_{i\in K'}e_i\), of dimension five. For \(i,j\in K'\) and \(k\notin K'\), \((\beta Y_j)Z_k e_i=0\) by the original trace test. Hence \(Z_k(T_A')\subset C_1\) outside \(K'\).

If \(\beta(b)=0\), then \(J\cap K'=\varnothing\), since all \(X_i\) in \(K'\) kill \(b\). Delete the three packets, leaving at least 18 labels. Pass to \(A'=A/Ka\) and \(B'=\ker\beta/Kb\), of dimensions seven and six. This preserves the trace since \(Z\) kills \(a\), \(X\) kills \(b\), and \(Y\) takes values in \(\ker\beta\) for remaining labels. Now \(Y(T_C)\) is in the fixed line \((B_0\cap\ker\beta)/Kb\). The image of \(T_A'\) in \(A'\) has codimension at most three.

If \(\beta(b)\ne0\), then \(J=K'\), since every \(X_i\) in \(K'\) is nonzero on \(b\). There are 23 labels outside \(I\cup J\). Use \(A'=A/Ka,\ B'=\ker\beta\), both of dimension seven, the latter identified with \(B/Kb\). Now \(Y(T_C)\subset B_0\cap\ker\beta\), a fixed two-space. Also \(a\notin T_A'\), since otherwise the five \(Z_i a\) at \(I\) would lie in \(C_1\). The image of \(T_A'\) therefore has codimension two in \(A'\).

In either case write \(g\) for the dimension of the fixed space containing \(Y(T_C)\), and \(d'\) for the codimension of the image of \(T_A'\) in \(A'\). Split the trace into the \(C_2\)-part and the \(T_C\)-part. Impose \(Y(C_1\cap T_C)=0\) using at most \(g\) linear conditions. Then \(Y\pi_{T_C}Z\) kills the image of \(T_A'\) and has image in the fixed \(g\)-space. The \(T_C\)-part vanishes upon setting the \(g d'\)-dimensional block of \(X\) from that \(g\)-space to \(A'/\overline{T_A'}\) to zero. Using the label-selection argument of §1, we have lost at most \(g(1+d')\) labels. The \(C_2\)-part of the trace is ordinary rectangular multiplication with one dimension three. In the first case it would recover at least \(18-4=14\), against \(Q(7,6,3)\le12\). In the second it would recover at least \(23-6=17\), against \(Q(7,7,3)\le14\). Both caps use (2).

The eight choices of preferred lines from the three pairs are covered, excluding 33.

## Primary comparison and exact replay

Fresh searches on Dec. 21, 2026 before and after the proof covered arXiv, GitHub, Hexagon, and 2025–2026 exact subrank preprints. [Vengrovski's rectangular bound](https://hexagonmath.org/2612.04515v1) supplies the input inequalities, and [his side-five result](https://hexagonmath.org/2612.04595v1) supplies the projection-loss strategy and the cognate one-line argument. [Kopparty–Moshkovitz–Zuiddam](https://arxiv.org/abs/2002.09472) concerns exact and border subrank; its exact result does not settle this case. Our preceding projection recurrence reduces the side-eight upper bound to 33, including after the separately proved \(Q(6,6,6)=18\). The 32-label lower is classical. We found no exact unrestricted upper bound of 32 in the searched primary sources; this is not a claim of exhaustive priority.

Run the standalone replay with:

    shasum -a 256 -c SHA256SUMS
    set -o pipefail; python3 -B verify.py | cmp - verified.json

The replay checks all ordered coefficients of Blackburn's lower witness, the integer capacity inputs, the cyclic gauge ranks over the integers and F2, and the mixed-case residual contractions in coefficient bases. The all-field theorem is proved above; it is not inferred by testing finitely many fields.
