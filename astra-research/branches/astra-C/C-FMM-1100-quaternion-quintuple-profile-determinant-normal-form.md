# C1100. The (5,1,1) chart leaves exactly two scalar valuation degrees of freedom beyond the common gaps

This is a *necessary valuation normal form only*, not an exclusion of the remaining multiheaded three-cluster chart. Use notation from C1099. Label the quintuple by \(0,\ldots,4\), singleton levels by \(s,t\).

For each role \(A\) and quintuple triple \(I\) put \(x_A(I)=\eta_A(I,s)-\eta_A(I,t)\). The determinant balance with cut triple consisting of one singleton and the two quintuple indices \(P=T\setminus I\), compared with the same cut at the opposite singleton, gives
\[
  (u_t-u_s)+(M x_A)(I)-x_B(I)-x_C(I)=0.
\]
Here \(M\) is Petersen adjacency, acting on quintuple triples by joining pairs intersecting in one index (complement identifies them with disjoint two-sets). Subtracting cyclic versions gives \((M+\mathrm{Id})(x_A-x_B)=0\), hence \(x_A=x_B=x_C\). Indeed \(M^2=2\mathrm{Id}-M+\mathbf1\mathbf1^T\) by counting common neighbors, the constant eigenvalue is 3, and the other roots satisfy \(z^2+z-2=0\); thus neither \(-1\) nor 2 is an eigenvalue. The common equation \((M-2\mathrm{Id})x=(u_s-u_t)\mathbf1\) then forces \(x\) constant. Since for each role/triple at most one outside level may have positive \(\eta\), globally exactly one candidate singleton can have \(\eta=e\ge0\), the other has \(\eta=0\). This removes the naive billion support branches.

Exact rational elimination of the base C1099 determinant rows on each of the two remaining branches verifies:
- every pair gap \(d(i,j)\) is common to the roles;
- every core quadruple deficit is the same \(\xi\), and every core triple second Newton order is \(\ell=(\xi-e)/3\);
- \(u_i=-\sum_{j\ne i}d(i,j)-\xi/2\) on the core;
- \(u_s=-\xi/6-e/3\) for the active singleton, \(u_t=-\xi/6-4e/3\) for the other.

The exact replay is `python3 fmm_C1100_quintuple_balance_scout.py`. It checks that all of the displayed formulas are forced, though the homogeneous linear dimension remains 12 (ten common gaps, plus \(\xi,e\)); the normalized variables are still subject to genuine valuations and \(e\ge0\). Ordinary tropical Plücker relations imply \(d(i,j)+\ell\ge0\): take two other fixed core indices, run the quadrilateral Plücker relation on the two chosen core and two singleton indices, and compare the core-quadruple × both-singleton term to the two equal core-triple terms.

Unlike C1099, the five-site local encoder has rank four, so weighted pairings do not recover a rank-five order by the previous square determinant argument. Also neither singleton's weight is known to be a unit. Treating either assumption as automatic would misstate the conclusion. A useful next test is to use the one-dimensional kernel of each role's core Vandermonde frame and two-low contractions to constrain \(\xi,e\); no such additional conclusion is claimed here.
