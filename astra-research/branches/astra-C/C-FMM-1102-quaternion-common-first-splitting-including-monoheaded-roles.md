# C1102. The first splitting partition is common even when an entire role is monoheaded

The hypothetical characteristic-two division quaternion seven-term arc of C1091 carries, in each role, an intrinsic first-splitting partition. These three partitions coincide **without requiring two distinct residue heads in every role**. Furthermore, if the shared partition has at least three parts, the three roles are either all multiheaded or all monoheaded. Mixed mono/multi-headed arcs necessarily have exactly two first-splitting clusters. For an all-monoheaded arc with at least three parts, the cubic residue frame of the multiheaded case is replaced by a rank-three parabolic first transverse frame at the indicated rescaling. No exclusion or upper bound for that remaining chart.

Use C1093's uniform divided slope setup in each role, which did not need multiple actual residue levels until its last triangle deduction. Thus \(x_i=1+u t_i\), all pairwise \(t_i\) distinct as Laurent elements, and the common nonconstant \(z_i\in F\) satisfies \(P_A(i,k)/\varepsilon^r\bmod\varepsilon=z_i+z_k+c_A\). Set
\[
 d_A=\min_{i<j}\nu(t_i-t_j),\qquad R_i=x_i^{-1},\qquad
 S_i=\frac{R_i-R_0}{\varepsilon^{d_A}}\bmod\varepsilon.
\]
At least two of these \(S_i\) differ. Their equality partition is the first-splitting partition, equivalently reduction of \((t_i-t_0)/\varepsilon^{d_A}\), because multiplication by the nonzero field derivative gives the same primitive differences when \(d_A>0\), and inversion is injective when \(d_A=0\). Sum the exact divided-slope relation
\[
 (y_i/x_i)+(y_k/x_k)=(R_i+R_k)P_A(i,k)/u
\]
around any triple and divide by \(\varepsilon^{r+d_A}\), which is valid on every term of this identity since \(R_i+R_k\) has valuation at least \(d_A\). Reduction gives
\[
 (S_k+S_l)z_i+(S_l+S_i)z_k+(S_i+S_k)z_l=0.
\]
Since some \(S\) values distinct, \(z_i=\alpha_A S_i+\beta_A\) with \(\alpha_A\ne0\) (the same seven \(z_i\)'s are nonconstant in all modes by C1093). Thus every role's first-splitting partition is exactly the equality partition of \(z_i\).

If \(d_A>0\), all the \(S_i\) lie on a one-dimensional \(K\)-line in \(F\) since
\[
 S_i=\frac{u}{(x_0^0)^2}\left((t_i-t_0)/\varepsilon^{d_A}\bmod\varepsilon\right).
\]
In particular the \(z_i\)'s are affinely \(K\)-collinear. If \(d_B=0\), the \(S_i\) are translates of \(R_i^0=(1+u t_i^0)^{-1}\), which lie on the smooth affine conic \(R_0^2+R_0+aR_1^2=0\) in \(F\) coordinates \(R=R_0+u R_1\) (here coordinate subscripts are not term indices). Indeed \(R^2=R_0\) for such \(R\), since \(1/R=1+u t\) and \(R^2\in K\). Any line meets this conic in at most two points: substituting its affine nonzero direction leaves the leading quadratic coefficient equal to that direction's nonzero field square. So if at least three \(z_i\) values occur, the monoheaded first lens and multiheaded actual residue profiles cannot coexist.

Finally suppose a role is monoheaded with \(d=d_A>0\). Take the exact two-point shear at pivots with different first-lens levels (as in C1093), so \(y\) vanishes there. Every \(y_i=O(\varepsilon^{r+d})\) follows by multiplying \(P_A\) against the scalar gap from a pivot. Put \(Y_i=(y_i/x_i)/\varepsilon^{r+d}\bmod\varepsilon\) and write \(\tau_i=(t_i-t_0)/\varepsilon^d\bmod\varepsilon\in K\). The exact divided-slope identity and \(z_i\) affine with nonzero slope in \(S_i\) give \(Y_i=\alpha+\beta\tau_i+\gamma\tau_i^2\) with \(\gamma\ne0\) in \(F\); this follows by fixing one pivot in the identity and expanding the product of its parameter difference and its affine \(z\)-sum. After low-axis rescaling by \(\varepsilon^{-d}\) about its pivot and transverse rescaling by \(\varepsilon^{-(r+d)}\), the residue coefficient functions have span \(\langle1,\tau,\tau^2\rangle\) when at least three lens levels exist: the quadratic transverse jet lies on a single nonzero \(K\)-line, and the remaining coefficients are affine. In particular the fourth dimension is not visible at the same order, so one cannot directly apply C1099's cubic Hermite/frame arguments to the monoheaded case.
