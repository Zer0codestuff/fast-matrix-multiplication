# Finite certificates for simultaneous full-unit linear selectors

This result concerns exact cancellation masks and constrained paid-slice selectors in ordinary, general-purpose matrix multiplication. It does not decide a polynomial rank constraint of corank greater than one or the existence of an ordinary rank decomposition.

## Bounded normal form over integer Laurent series

**Theorem.** For a fixed integer polynomial matrix \(C(t)\), deciding whether \(C(t)u=0\) has every coordinate of \(u\) a unit of \(\mathbb Z((t))\) reduces to finitely many integer linear systems. A positive instance has a polynomial witness. An effective bound on its degree follows from saturation indices of coordinate projections of the polynomial kernel. The witness can preserve its coordinate valuation order, ties and leading signs.

Let \(P=\mathbb Z[t]\), \(\widehat P=\mathbb Z[[t]]\), and \(K=\ker_P C\). A full-unit \(u\) is exactly a vector whose coordinates have leading coefficients \(\pm1\), and multiplication of the entire vector by a Laurent monomial normalizes its earliest valuation to zero. This also handles a Laurent-polynomial coefficient matrix after clearing a common monomial. For each subset \(J\) of coordinate labels put \(M_J=\pi_J K\subseteq P^J\). Its ascending chain \(M_J:t^a\) stabilizes by Noetherianity. Let \(c_J\) be a saturation index, obtained by successively computing module colons and checking equality. Polynomial syzygy and module operations over \(\mathbb Z[t]\) can be used to compute these data; no claim about a fast worst-case bound is made.

By [flatness of Noetherian completion](https://stacks.math.columbia.edu/tag/00MB), the completed kernel is \(\widehat P K\), whose projection is \(\widehat P M_J\). The colons commute with this flat extension: take the kernel of multiplication by \(t^a\) followed by the quotient map \(P^J\to P^J/M_J\). The same saturation indices therefore apply after completion.

Suppose two consecutive distinct valuations of a normalized solution are \(a<b\), and let \(J\) be the coordinates of valuation at least \(b\). Write \(\pi_J u=t^b z\). If \(b-a>c_J+1\), the completed saturation implies \(t^{c_J}z\in \widehat P M_J\). Lift \(t^{c_J}z\) to \(k\in\widehat P K\), so
\[
  u_{\rm early}=u-t^{b-c_J}k\quad\text{has }\pi_Ju_{\rm early}=0 .
\]
On \(J^\complement\), this subtraction and an addition of \(t^{a+1}k\) cannot alter the leading sign or valuation, since \(b-c_J>a+1\). On \(J\), the new vector \(u_{\rm early}+t^{a+1}k\) shifts every late coordinate by the same amount, advancing the next valuation to \(a+c_J+1\). This preserves all later gaps, the complete ordering and all leading signs. Apply it in increasing order of valuation groups.

It follows that \(\max_i\operatorname{val}u_i\le D=(r-1)(1+\max_{J}c_J)\), where \(r\) is the number of coordinates. Much smaller bounds use the individual \(c_J\) along the chosen ordered partition. Fix the profile of valuations in \([0,D]\) and its signs. Express \(u\) in terms of any finite polynomial generating set of \(K\). Truncating the coefficients of that expression at degree \(D\) yields an exact polynomial kernel element while retaining every required coordinate jet. The leading vanishing and signed-coefficient conditions are thus finite integer linear equations on the truncated generating coefficients. Checking solvability by integer normal forms and looping over the bounded profiles is exact; it certifies both positive and negative outcomes. A direct coefficient truncation of \(u\), rather than of its expression in generators, would not in general preserve the kernel.

The \(c_J+1\) step cannot in general be replaced by \(c_J\), even for a single MM selector equation. For \(t^L(u+v)=w\), the projection to \(w\) is the ideal \((t^L)\), with \(c_{\{w\}}=L\). If \(u,v\) have valuation zero and opposite leading signs, then \(w\) has valuation at least \(L+1\). The bound is attained by \(u=1+t,v=-1,w=t^{L+1}\). The independent polynomial replay adds 30 tests compressing arbitrarily long supplied gaps in this family.

The homogeneous statement also decides \(C(t)u=b(t)\) with every \(u_i\) a unit: homogenize using an extra unit \(u_0\) and divide the final vector by \(u_0\). The homogeneous polynomial witness need not give a polynomial inhomogeneous witness. These statements apply to vectors of weighted dyad constraints and to linear reciprocal-cofactor cancellations; they do not turn a nonlinear target rank into a linear system.

## Optimal paid rank is a linear problem via complementary kernels

For split first and second factor matrices \(A:R^r\to R^a\), \(B:R^r\to R^b\) over \(R=\mathbb Z((t))\), let \(A_\perp\) have rows giving a basis of \(\ker A\), and similarly \(B_\perp\) for \(B\). For any diagonal \(D\) with unit weights, the primal and dual cokernels canonically agree:
\[
 \operatorname{coker}(A D B^\mathsf T)
 \ \cong\ R^r/(\ker A+D\,\operatorname{im}B^\mathsf T)
 \ \cong\ \operatorname{coker}(B_\perp D^{-1} A_\perp^\mathsf T).
\]
The two quotients are induced respectively by \(A\) and \(B_\perp D^{-1}\), which are both split epimorphisms. Here \(\ker B_\perp=\operatorname{im}B^\mathsf T\), by split duality. In particular over the fraction field
\[
  \operatorname{rank}(A D B^\mathsf T)
  =a+b-r+\operatorname{rank}(B_\perp D^{-1} A_\perp^\mathsf T).
\]
This is an application of the classical [complementary-nullity theorem](https://pmc.ncbi.nlm.nih.gov/articles/PMC2906572/), not a new identity for ranks of matrix blocks.

If \(a+b\ge r\), attaining the Sylvester floor \(a+b-r\) is equivalent to making the **entire** complementary dyad matrix zero. The equations are linear in the reciprocal selector weights even for arbitrary excess slot counts, not only in corank one. When the complementary matrix is zero the primal cokernel is free, so its paid matrix splits with the required rank. If \(a+b<r\), the actual floor zero is tested by the primal linear dyad cancellation. For fixed charts whose kernel bases are Laurent rational functions with integral Laurent expansions, clearing denominators puts this system exactly under the finite normal form above. In particular no nonlinear minor equations are needed to decide the *optimal Sylvester payment*. Payments above that floor still require additional rank constraints.

For Strassen \(a=b=4,r=7\). Each mode has a four-column minor \(\pm1\), and each of the three complementary dyad banks has a full seven-column minor \(\pm1\), independently verified by determinant expansion. These nonzero minors persist for any regular lift of the pinned leading factors over any characteristic. Thus no nonzero vector of reciprocal selector weights can reach rank one; the independent exact rank-two witness in the preceding checkpoint attains the best possible width in the pinned chart. This short proof supersedes the earlier characteristic-zero valuation casework for this same scoped claim. It does not say that pole-cancelling normalized factor charts must admit a regular leading Strassen presentation.

## Constant coefficients: a signed integral column flag

Let \(c_1,\ldots,c_r\in\mathbb Z^m\) be the columns of \(C\). There is a full-unit solution exactly when there are an ordered partition \(S_0,\ldots,S_d\) of its labels and signs \(\epsilon_i\in\{1,-1\}\) such that at every grade \(k\)
\[
 \sum_{i\in S_k}\epsilon_i c_i \ \in\
    \operatorname{span}_{\mathbb Z}\{c_i: i\in S_0\cup\cdots\cup S_{k-1}\}.
\]
The grade-zero lattice is the zero lattice. Necessity follows by looking at the coefficient of each distinct valuation in a Laurent solution: only the new leading signs and coefficients on earlier columns contribute. Conversely, first assign \(u_i=\epsilon_i t^k\) for \(i\in S_k\). Use an integer representation in the earlier lattice to cancel the grade-\(k\) residual by adding degree-\(k\) coefficients only to earlier units. These adjustments never change leading signs and are independent across grades. This resembles the classical [Rado columns condition](https://gdz.sub.uni-goettingen.de/id/PPN318140470), but uses signs, actual integer spans (not rational spans), and decides full-unit Laurent solutions rather than kernel partition regularity.

For an \(n\)-row weighted dyad chart with \(n+1\) slots, apply the criterion to the cofactor products \(c_i\) in \(\det M=(\prod_i d_i)\sum_i c_i/d_i\). It exactly decides singularity under full integral Laurent unit reweighting, and Sylvester makes the successful rank exactly \(n-1\). This is a fixed-chart fraction-field rank statement. A split paid factorization for shared refunds may impose an additional unit-minor condition.

A genuine length-three ordinary dot chart distinguishes local and integral criteria even when the first signed-sum test succeeds. Take \(A=(I_3\mid (1,1,1)^\mathsf T)\), \(B=(I_3\mid (10,10,3)^\mathsf T)\). Output coefficients \((1,-1,-2,1)\) give an invertible integer target matrix of determinant \(-1\), so a unimodular input gauge gives the exact ordinary dot. Up to global sign the cofactor products are \((10,10,3,1)\). The only possible earliest signed groups are the opposite pair on the two 10's. The residual signed sums on 3 and 1 are never zero modulo 10, for either a nonempty proper group or the entire pair. No full integral Laurent unit selector drops rank. Nevertheless constants \((-1,1,1,-3)\) give a unit relation in \(\mathbb Z_{(p)}\) for every \(p\ne3\), and \((1,1,-1,-17)\) does so at 3. Thus even simultaneous local solvability at every prime and the existence of a first signed group do not constitute a global solution. In the other direction, \((2,2,3,5)\) has no all-sign constant solution, but \((1-4t,-1,t,t)\) is a polynomial full-unit solution.

The number of necessary grades can grow. For \(m\) rows, take the pair \(e_0,e_0\), followed by \(e_i,e_i+3e_{i-1}\) for \(i=1,\ldots,m-1\). At each step, the highest new index in an admissible signed group has to enter with opposite signs in both its columns. If the preceding index is not already in the occupied lattice, the induced entry \(\pm3\) cannot cancel against at most two new leading signs of size one. This forces the pairs to be admitted one grade at a time. The bound is attained by giving each pair opposite degree-\(i\) signs and giving its first coordinate an extra \(+3t^{i+1}\) except at the last grade.

## Reproduce

Run python3 integral_flag.py in this directory. The standard-library checker rebuilds the ordinary dot gauge and all nine exact coefficients, calculates the four cofactor products by independent permutation determinants, checks the local solutions and integer impossibility, verifies six grade ladders with 672,576 signed group checks, and verifies 30 polynomial gap compressions. The exact data are in integral-flag-audit.json. Run python3 verify_dual.py for 64 exact Strassen coefficients, three mode-basis minors and three complementary-bank minors. These fixed cases corroborate the normal-form proof; they are not a general implementation of the polynomial module algorithm.
