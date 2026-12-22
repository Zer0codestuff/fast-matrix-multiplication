# F299 — Fixed-width orientation failure is generic in a two-parameter physical Strassen gauge family

**Theorem.** Consider the same seven Strassen products, transformed by the three cyclic shear gauges \(H(y),H(z),H(y)\) of D791/F295, now for any real \(y,z>0\). Give them their **actual** Frobenius coefficient table and the physical row/column-flip orientations, with mean rate \(m(y,z)\) and largest atom \(B(y,z)\). In the open region \(B<m\):

1. Every positive rational gauge with \(v_2(y)=0,\ v_2(z)=-2\) has strictly larger worst-output rate for **any fixed controller width**, even with arbitrary time-dependent transitions. This rational subfamily is Euclidean dense.
2. Every pair of gauge coordinates **algebraically independent over \(\mathbb Q\)** has the same unavoidable fixed-width gap. Thus failure of fixed-width attainment is not isolated: the possible exceptions in this region lie on a countable union of rational algebraic curves, a Lebesgue-null meagre set.
3. At each of the above parameters, polynomial-width attainment with constant prefactor and one infinite schedule follows from F298; exact polynomial construction there is stated for fixed algebraic tables, not transcendental inputs.

The gap in 1–2 depends on the state budget and gauge pair; this is no comparison of base rates between gauges and does not affect the seven products. F295/F296 give explicit local rate-gap certificates at the original D791 parameter; the generic statement below gives a qualitative positive gap, not an effective uniform value across the entire real region.

## 1. Symbolic positive columns on the entire positive quadrant

Use \(H(u)=\begin{psmallmatrix}1&1/2\\0&u\end{psmallmatrix}\) and put
\[
 c_0=z/y+y/z,\quad
 c_1=(y+1/(4y))\,t,\quad
 c_2=(z+1/(4z))/y,\qquad
 t=\sqrt{1+1/(4z^2)}.
\]
Direct multiplication of the three trace-leg matrices \(G_i M_i G_{i+1}^{-1}\), \(G=(H(y),H(z),H(y))\), gives the Frobenius input norm products \(c_0,c_1,c_2,c_1,c_2,c_1,c_1\) in the standard Strassen ordering of F295. The corresponding absolute output entries, written as lists in trace orientation, are
\[
\begin{array}{c|c|c}
\text{indices (0-based)} & |W| & \text{sum}\\ \hline
0 &(1,0,0,1)&2\\
1,5 &(0,1/(2y),0,1)&1+1/(2y)\\
3,6 &(1,1/(2y),0,0)&1+1/(2y)\\
2,4 &(1/2,1/(4y),y,1/2)&1+1/(4y)+y .
\end{array}
\]
For \(y,z>0\) the displayed sign groups do not change; the square-root products are exactly the positive roots. Thus \(b\) lies in a single-quadratic function field, and
\[
 m=\tfrac12 c_0+(1+1/(2y))c_1+\tfrac12(1+1/(4y)+y)c_2.
\]

For \(v_2(y)=0,\ v_2(z)=-2\), we have \(v_2(c_0)=-2\), \(v_2(c_1)=-2\), \(v_2(c_2)=-2\); the root factor \(t\) has valuation zero because its defining square is \(1\) plus an element of valuation \(2\). These hold under either local root sign. The single \(c_0\) column contributes \(2c_0\) to \(4m\), of valuation \(-1\). The four \(c_1\) columns contribute \(4(1+1/(2y))c_1\), valuation \(-1\). The two \(c_2\) columns contribute \(2(1+1/(4y)+y)c_2\) of valuation \(-3\), unique minimum. Therefore \(v_2(m)=-5\), and every normalized \(a[x,t]=b[x,t]/m\) has valuation at least one, since the raw atoms' minimum is \(-4\). F296 applies. To see density, approximate each \(y\) by odd numerator over large odd denominator, and each \(z\) by odd numerator over four times a large odd denominator. These choices satisfy the two valuations and approximate any positive pair.

## 2. Functional specialization of an entire infinite controller

Let \(Y,Z\) be independent indeterminates. The symbolic table and all the normalized transfer matrices for any fixed depth-dependent choices of orientations and successor states have entries in
\[
 \mathcal K=\mathbb Q(Y,Z,T),\qquad T^2=1+1/(4Z^2).
\]
The right-hand side is not a square in \(\mathbb Q(Y,Z)\): its factor \(4Z^2+1\) has odd multiplicity. For positive real algebraically independent \(y,z\), evaluation with \(T=t>0\) is a field embedding \(\mathcal K\hookrightarrow\mathbb R\). Indeed rational functions in \(Y,Z\) are faithfully evaluated by algebraic independence. If a nonzero \(f+g T\) vanished, squaring would make its nonzero norm \(f^2-g^2(1+1/(4Z^2))\) vanish; nonsquareness excludes an identically zero norm.

Fix a state budget \(q\). If at the given real gauge no finite window had a strictly positive minimum entropy deficit over all finite layer choices and arbitrary real initial probabilities, then an exactly uniform law would exist for windows of every length. For each fixed length the set of choices of layer descriptions is finite and the simplex compact, so infimum zero really is attained. Passing to a diagonal subsequence of the finite layer alphabets and probabilities gives a single infinite depth sequence and a probability vector \(\sigma\) such that \(\sigma v_w(y,z)=1\) for **all** finite words, including the empty one. We use only this hypothetical law, not stationarity or any assumption that its probabilities are algebraic.

Keep this infinite depth sequence of discrete choices, but view the transfer columns \(v_w(Y,Z,T)\) symbolically in \(\mathcal K^q\). Select a finite basis from them, and pivot coordinates where the basis restrictions are invertible. This yields a vector \(\lambda(Y,Z,T)\in\mathcal K^q\) supported on the pivots evaluating to 1 on that basis. At the original real specialization it agrees with \(\sigma\) on their span. Consequently each rational algebraic expression \(\lambda v_w-1\) evaluates to zero at the original pair and must be identically zero in the field by faithfulness. This is a finite linear-algebra argument even though the **conclusion** concerns every word of an infinite schedule.

Near the original pair the pivot determinant remains nonzero on the positive square-root branch, since it is a continuous nonzero analytic function there; all entries and \(m>0\) are continuous. Therefore choose one positive rational gauge \(y',z'\) in that neighborhood with the local valuations of §1, thereby avoiding the **single finite set of denominators** involved in \(\lambda\). All transfer expressions have only the gauge denominators and powers of \(m\), never zero in the positive quadrant. The identities \(\lambda v_w=1\) thus simultaneously specialize for every finite word on this same infinite depth sequence. But the new normalized transfers all have entry valuation at least one, and any fixed algebraic \(\lambda(y',z',t')\) has finite smallest coordinate valuation. For lengths exceeding its negative, their product has positive valuation and cannot equal one. This contradiction proves a finite-window deficit at the original algebraically independent pair. Apply entropy subadditivity over those windows as in F296 to obtain a strict exponential gap, uniform over width-\(q\) schedules.

The above works for every fixed \(q\). Thus any gauge pair that attains the optimum with bounded width must be algebraically dependent: it belongs to the union of zero sets of countably many nonzero integer polynomials in two variables. Each is Lebesgue null and nowhere dense. Separately, for each fixed \(q\), bounded-width rate attainment is closed relative to \(B<m\), being the intersection over finite lengths of the compact-simplex feasibility sets for exact uniform words. The converse used here is that an exact infinite law from an initial probability vector bounds every initial state in its positive support by the reciprocal of its fixed mass; it gives an actual deterministic starting state with rate \(m\). The fixed-width failure set is therefore open dense for each \(q\) (finite-window positive margin persists locally). Measure zero uses the stronger algebraic-independence specialization, not Baire category alone.

## Replay and scope

`f299-replay/check_symbolic_gauge.py` verifies the three Laurent-polynomial squared input norm products and all signed output entries by symbolic coefficient arithmetic, then samples positive rational gauges in the stated local valuation class. The density and generic argument is functional, not a statistical inference from those samples. The finite-width class permits transitions varying completely freely with depth but not with input data or the output word. No publication.
