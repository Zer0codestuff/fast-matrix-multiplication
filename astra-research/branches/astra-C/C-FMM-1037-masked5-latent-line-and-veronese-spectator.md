# C1037. Width-five mask, the actual slack-one spectator and determinant budgets

Geometric border, arbitrary characteristic. This is a new sheaf computation/necessary ledger, **not a rank-15 lower**. The crossed saturation F812 is separate. Write the mask as \(M_4+\beta(a s_1+b s_2)\), \(a,b\) independent spanning the physical ruling line \(\ell=\mathbf P\langle a,b\rangle\) of the short rank-one quadric \(D\subset X=\mathbf P^3\). Write \(Q\) for the universal rank-three quotient, \(\Lambda=\wedge^2Q=Q^*(1)\), \(\mathscr T_v=Q/\mathcal Ov\) for the reflexive rank-two image of \(v\wedge\), of class \([Q]-[\mathcal O]\).

## 1. The native rectangular spectator and its bidual

The two-output spectator \(K_s:Q\to\Lambda^2\) sends \(w\mapsto(a\wedge w,b\wedge w)\), where here \(\Lambda^2\) means two copies of \(\Lambda\). It is generically injective, rank 3 off \(\ell\), rank 2 along \(\ell\). Its cokernel \(S\) is torsion-free (it has projective dimension at most one by injectivity; rank is constant in codimension one, and depth at any point of codimension at least two is at least one). Define
\[
  \Phi:S\to \mathcal O(1)^3,\qquad
  (x,y)\mapsto(a\wedge x,\ b\wedge y,\ b\wedge x+a\wedge y).
\]
The three maps kill \((a\wedge w,b\wedge w)\), including in characteristic two. They are jointly surjective off \(\ell\) since \(a,b\) are independent in Q there. On a chart along \(\ell\), choose \(a=e_1\) and \(b=t e_1+u e_2+v e_3\) in Q with \((u,v)\) the ideal of \(\ell\). Along the divisor chart the residual target relation is \(t^2 U+V-tW=0\); reducing against the first and cross pivots, its actual image is the ideal \((u,v)\), since the second bundle's \(x_{12}\) and \(x_{13}\) coefficients in the residual row are \(\pm v,\pm u\). (The alternate chart exchanges \(a,b\).) Thus
\[
 0\longrightarrow S\longrightarrow \mathcal O(1)^3
 \xrightarrow{(t^2,s^2,-st)} \mathcal O_{\ell}(3)\longrightarrow0
\]
where \([s:t]\) parameterizes \(\ell\), with signs of \(s,t\) chosen by the local proportionality convention. In particular \(S^{**}=\mathcal O(1)^3\), and the quadratic coefficient trio is a basis also in characteristic two. On the right, the twisted dual scalar block has cokernel \(\mathcal O_\ell\), either by \(\operatorname{Ext}^1(S,\mathcal O(1))=\operatorname{Ext}^2(\mathcal O_\ell(3),\mathcal O(1))\) (regular line of normal determinant \(\mathcal O_\ell(2)\)) or directly by the same two-column ideal computation. Hence the exact native **left** cokernel is \(S\oplus i_*O_D(3,0)^4\); the exact native **right** cokernel is \(\mathcal O_\ell\oplus i_*O_D(0,3)^4\). The full masked Koszul rank is 27, not 28.

Any rank-one subsheaf \(L\subset S\) has \(\deg c_1(L)\le1\) by injection of its bidual into \(\mathcal O(1)^3\). If its degree is 1 and it is saturated in \(S\) (quotient torsion-free), its bidual image is a constant line \(\mathcal O(1)v_0\). The vector \(v_0\ne0\) contracts the three binary quadratics to a nonzero quadratic, so its saturation in \(S\) is exactly \(\mathcal O(1)v_0\cap S=I_\ell(1)v_0\). Furthermore \(S/L\) injects into the quotient \(\mathcal O(1)^2\) with cokernel the length-two zero scheme of that quadratic on \(\ell\) (compare \(O(1)\hookrightarrow{\cal O}_\ell(3)\) after factoring \(O(1)\twoheadrightarrow O_\ell(1)\)). Its exact K-class is therefore that of *two* regular scalar cokernels \(I_p(1)\), even if the two points coalesce.

## 2. Two branch-independent Chern budgets, one conditional refinement

Assume a border-14 arc and let \(E_\eta=\bigoplus_{i=1}^{14}\mathscr T_{a_i}\) be the term-image sheaf in the generic fiber. The right restriction \(E_\eta^*(1)\to G_\eta^*(1)=9\Lambda\) has generic rank 27, irrespective of whether the other term map \(E_\eta\to 10\Lambda\) has rank 27 or 28, since their composite already has rank 27. Its kernel is rank-one reflexive (kernel into a locally free target from a reflexive source; use depth and torsion-free image), hence \(\mathcal O(e)\). Its upper degree \(e\le0\) follows since each \(\mathscr T_{a_i}^*(1)=\mathscr T_{a_i}\) and a section of \(\mathscr T_{a_i}(-e)\) at \(e>0\) vanishes: \(0\to O(-e)\to Q(-e)\to\mathscr T_{a_i}(-e)\to0\), \(H^1(O(-e))=0\), and \(H^0(Q(-e))=0\) by the universal quotient. No slope theorem or assumption on distinct centers needed.

Take the true flat Quot limit of this right row-image cokernel. It is an actual quotient of the right native cokernel in §1 (native image factors into generic term row image, then closure). Its class is
\[
 [9\Lambda]-14([Q]-[O])+[O(e)],
 \quad\operatorname{ch}=(0,\ 4+e,\ 7+e^2/2,\ -25/3+e^3/6)
\]
in powers of the hyperplane. Therefore \(e\in\{-4,-2,0\}\); nonnegative even \(4+e\) is twice the rank \(r=(4+e)/2\) over D. If one first takes the actual image of \(i_*O_D(0,3)^4\) in this quotient and normalizes it to \(E_R\), its remaining quotient is \(O_\ell\) (write \(b_\ell=1\)), or a finite quotient of \(O_\ell\) (write \(b_\ell=0\)); in the latter case its length \(q_\ell\ge0\). Consequently
\[
 a+b=7+e^2/2-r-b_\ell,\qquad
 \operatorname{ch}_2(E_R)+2a-b-5r/3=
 -25/3+e^3/6-\bigl(-b_\ell+(1-b_\ell)q_\ell\bigr)
\]
for \(c_1(E_R)=(a,b)\). This GRR is the pushforward from \(D\) with \(td(O_D(2,2))^{-1}=1-u-v+4uv/3\); \(\operatorname{ch}(O_\ell)=(0,0,1,-1)\).

In the left-full branch (generic \(\operatorname{rank}(E_\eta\to10\Lambda)=28\)), its image is the injected direct sum and the left flat Quot has rank 2 and first Chern degree 6. Let \(B_{\rm act}\) be its actual image of \(i_*O_D(3,0)^4\), of rank \(r_L\) on \(D\). The remaining quotient is \(S/L\) for some rank-one \(L\subset S\); \(6=2r_L+3-\deg c_1(L)\), so \(r_L\le2\). If \(r_L=2\) **and** \(S/L\) is torsion-free, the degree is 1 and §1 gives exactly the ordinary F747 left width-four active K-class after subtracting \(S/L\). On the right the ordinary F747 width-four normalized numbers occur when \(e=0,b_\ell=1\). These identities alone do not pair the actual subsheaves; in particular no automatic saturation of L or survival of \(O_\ell\) follows. The generic-left-rank-27 branch is not handled by this left ledger.

## 3. What remains

To exclude rank 14, one must link the generic single right relation (and, in the left-rank-27 case, the left relation) to the *special* extra line quotient before applying the paired F747 determinant inequalities. Counting first Chern degrees separately, or assuming that flat limits retain the spectator direct sum, is insufficient. All previous pure-point width-eight remaining cases and the new width-five upper search remain open.

### Addendum: left-rank-27 exact ledger and the residual pairing divisor

If the generic left term map has rank 27, its kernel is likewise \(\mathcal O(f)\), \(f\le0\), by the same rank-one/reflexivity and no-positive-map argument. Its exact flat cokernel is rank 3 and of class \(10[\Lambda]-14([Q]-[O])+[O(f)]\). The torsion-free quotient of its special fiber must be the full native \(S\): \(i_*O_D(3,0)^4\) cannot map to it, and an equal-rank surjection from torsion-free S is an isomorphism. The torsion part is therefore wholly the actual quotient of native active \(i_*O_D(3,0)^4\). After normalizing to \(E_L\) its ranks and degrees satisfy
\[
 f\in\{-3,-1\},\quad r_L=(3+f)/2,\quad
 a_L+b_L=13/2+f^2/2-r_L,\qquad
 \operatorname{ch}_2(E_L)-a_L+2b_L-5r_L/3
   =-15/2+f^3/6.
\]
Indeed subtract \([S]=2[\Lambda]-[Q]\); the resulting class is \(8[\Lambda]-13[Q]+14[O]+[O(f)]\) and its ch in degrees 1,2,3 is \(3+f,13/2+f^2/2,-15/2+f^3/6\). Effective degrees along \(\ell\) and \(D\) are different and have not been identified.

In this branch the two generic kernel lines pair nontrivially by \(E_\eta\otimes E_\eta\to O(1)\), term by term: otherwise the left kernel lies in the hyperplane image of \(G\) over the function field, making the composite rank at most 26. The pairing is a section \(\Delta\) of \(O(1-e-f)\). Its divisor plus the generic right cokernel divisor is the generic determinant divisor of \(G\to H\) for the left image H. This is the ordinary codimension-one DVR calculation: the right map \(E^*(1)\to G^*(1)\) modulo its primitive kernel has determinant valuation equal to its torsion quotient, and projecting its dual hyperplane into \(E/O(f)\) adds exactly the valuation of the pairing with \(O(f)\). On the special fiber \(G\to H_0\) has determinant divisor \((4-r_L)D\), by the active-kernel description above. Under flat determinant extension (standard determinant of the torsion-free H over the regular total space, restricting in codimension one of the special fiber), the two normalized horizontal divisors sum to \((4-r_L)D\). Each is therefore supported on D after specialization, with the forced even degrees. This is consistent, not a contradiction.
