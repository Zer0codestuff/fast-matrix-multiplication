# C1094. Six head clusters and the five-cluster (2,2,1,1,1) profile are impossible

Assume a hypothetical seven-term characteristic-two division quaternion approximation has at least two reductions in all three modes. Apply C1093: the residue partition is common, scalar-jet depth \(r\) is common, and the scaled frames have on it a cubic evaluation curve. Here **six clusters (2,1,1,1,1,1)** and **five clusters (2,2,1,1,1)** are excluded by exact confluence valuations. For the other five-cluster profile \((3,1,1,1,1)\) the internal poles are forced to be exactly Lagrange weights in valuation; no exclusion of that profile yet. Seven clusters were excluded by C1092. No monoheaded claim.

## 1. First collision in Hermite form

In a mode let \(x_i=1+u t_i\), and \(\widetilde a_i=x_i+(y_i/\varepsilon^r)j\). Equal-head indices \(i,k\) have a positive finite gap \(\delta_A(ik)=\nu(t_i-t_k)\). The divided column \((\widetilde a_i-\widetilde a_k)/(t_i-t_k)\) is regular by C1093. At the common level \(t_0\) it gives exactly the tangent vector of the cubic chart
\[
 t\longmapsto 1+ut+\left(\alpha(1+ut)+\beta+\gamma/(1+ut)\right)j.
\]
To see this, reduce \(P_A(i,k)/\varepsilon^r=z_i+z_k+c_A=c_A\). The cubic bend has \(\beta=c_A/u\) by the triangle identity proof, and its displayed first derivative satisfies \(x_0 y'(t_0)+u y(t_0)=u\beta\). This uniquely determines the transverse chart derivative at the collision; the low derivative is literally \(u\). This does **not** assert second confluence when three levels collide.

Therefore, for a quadruple on distinct levels with some repeated levels counted twice but no triple, the determinant of the unscaled coefficient frame has valuation
\[
 2r+\sum_{\text{repeat pairs in quadruple}}\delta_A.
\]
Indeed subtract and divide the two involved columns in each repeated cluster. The reduced determinant is the cubic Hermite evaluation determinant, nonzero: a polynomial of degree at most three cannot vanish with the four prescribed value/first-derivative multiplicities. The passage to cubic evaluation uses multiplying each vector by a unit \(1+a t^2\), which preserves this Hermite rank (its formal derivative is zero here in any event). For a triple on three different levels wedge content is \(r\); for a triple on two levels with one pair it is \(r+\delta_A\), by the same Hermite rank and since the two low rows have rank two on the confluent triple. For all cases the valuation of a remaining first-factor evaluation after a primitive annihilator cut is the corresponding four-minor valuation minus the triple wedge content.

Write \(v_i=\nu(w_i)\). Each cut triple \(I=J^c\) has contraction determinant a unit, giving
\[
 \sum_{j\in J}v_j+\sum_{j\in J}(\nu\det A_{I+j}-\nu\|{\textstyle\bigwedge} A_I\|)
                   +\nu\det B_J+\nu\det C_J=0.
\]
It holds also cyclically for cuts in the other two modes. Every quadruple determinant is nonzero generically, as it occurs in the contraction determinant in a different mode. All norm/content notation here denotes the minimum valuation of exterior coordinates, not an ordered-field norm.

## 2. Two exclusions by scalar balances

**Six clusters.** Rainbow \(J\) with one double member and any three of five singletons has rainbow complement. The equations imply all singleton weights have valuation \(v_s\), both double members have \(v_d\), and \(v_d+3v_s+8r=0\). For \(J\) four singletons the complementary triple contains the double plus one singleton. The repeated gap in each augmented left minor cancels the triple's repeated gap: all four evaluations have valuation \(r\); both \(B,C\) quadruples are rainbow. Thus \(4v_s+8r=0\), hence \(v_d=v_s=-2r\). Now \(J\) the double plus two singletons has rainbow complement, all evaluations again valuation \(r\), but \(B,C\) determinants add the strictly positive penalties \(\delta_B+\delta_C\), contradiction.

**Five clusters, two doubles.** Rainbow \(J\) with one member of both doubles \(D,E\) and two singletons has rainbow complement. This gives per-cluster values \(v_D,v_E\), common singleton value \(v_s\), and \(v_D+v_E+2v_s+8r=0\). Take \(J\) as one \(D\) member plus all three singletons; \(I\) has the other \(D\) plus the pair \(E\). Three evaluations have valuation \(r\) and the \(D\) evaluation has \(r+\delta_{A,D}\), since augmenting with it yields two repeated pairs. So \(v_D+3v_s+8r+\delta_{A,D}=0\). Analogous and cyclic equations give \(\delta_{A,D}=\delta_{B,D}=\delta_{C,D}=d_D>0\) and the corresponding \(d_E>0\). Combining \(D,E\) gives \(4v_s+8r=-(d_D+d_E)\). But \(J=D\cup E\) has rainbow complement, all four evaluations valuation \(r\), and two-pair penalties \(2(d_D+d_E)\) across \(B,C\). It instead gives \(4v_s+8r=2(d_D+d_E)\), contradiction.

## 3. Five clusters with one triple: valuation-theoretic normalization

Let the triple be indices 1,2,3. Write \(\delta_{A,ik}\) for its three pairwise gaps in role \(A\). First take \(J=\{i,j\}\) inside the triple plus two singletons, omitting triple index \(k\). Then \(I\) is rainbow. Two evaluations have \(r+\delta_{A,ik}\) and \(r+\delta_{A,jk}\); both singleton evaluations have \(r\). This yields a common singleton value \(v_s\). Comparing cyclic versions yields
\[
 S_A-2\delta_{A,ij}=S_B-2\delta_{B,ij}=S_C-2\delta_{C,ij},
 \qquad S_A=\sum_{i<j}\delta_{A,ij}.
\]
Summing across pairs first gives equality of the \(S\)'s; then every \(\delta_{ij}\) agrees across roles. The corresponding determinant equation becomes
\[
 v_i+v_j+2v_s+8r+S+\delta_{ij}=0. \tag{1}
\]

In each scaled role choose the Newton divided difference \(V_{A,2}\) of the three colliding columns. It has zero low coordinates (those coordinates are linear functions of \(t\)), and some finite valuation \(\ell_A\); it need not be regular a priori. Divide it by \(\varepsilon^{\ell_A}\) to make it primitive. The first column and first divided difference have low rank two and the primitive second divided difference is high, so the **original** triple wedge has valuation \(r+S+\ell_A\). Augment with singleton \(s\): the four determinant valuation is \(2r+S+\ell_A+\eta_{A,s}\), where \(\eta_{A,s}\ge0\) tests the residual four determinant of the scaled primitive vectors. In one role at most one singleton has \(\eta_{A,s}>0\): modulo the value+tangent space at the triple center the remaining value on the cubic yields pairwise distinct projective lines for distinct singleton levels. This is simply the rational normal cubic projection from its tangent: in polynomial coordinates annihilating the value and derivative at \(t_0\) gives the two polynomials \((t-t_0)^2,t(t-t_0)^2\); the interposed scalar \(1+a t^2\) is unit. The nonzero primitive second divided difference gives one fixed line in that quotient.

Take \(J\) one triple index \(k\) plus all but singleton \(s\). The complement contains triple pair \(ij\) and singleton \(s\). Its wedge content is \(r+\delta_{ij}\). Then \(k\)'s evaluation has \(r+S+\ell_A+\eta_{A,s}-\delta_{ij}\) and the three singleton evaluations each \(r\). Both other determinant frames of \(J\) are rainbow. Thus
\[
 v_k+3v_s+8r+S+\ell_A+\eta_{A,s}-\delta_{ij}=0.
\]
Varying singleton \(s\) forces all \(\eta_{A,s}\) equal, hence all zero by the at-most-one rule. Take \(J\) the four singletons; from the triple-cut content and the vanishing \(\eta\)'s it follows \(4v_s+8r=0\). The last equations imply the same \(\ell\) in all roles and \(v_k=-2r-S-\ell+\delta_{ij}\). Plugging into (1) gives \(\ell=0\). We obtain
\[
 v_s=-2r,\qquad v_k=-2r-\sum_{h\in\{1,2,3\},\,h\ne k}\delta_{kh},
\]
and the three scaled roles' internal second divided differences are regular, primitive, and avoid all four singleton quotient lines. This is exactly the pole valuation of confluent Lagrange weights within the triple. Values and second-jet relationships are not determined by the argument. In particular a monomial ideal or perfect pairing in an interpolating algebra should not be assumed without verifying cancellation of the local singular-weight sums.
