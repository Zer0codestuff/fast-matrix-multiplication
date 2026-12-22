# C1129. A weaker relative-depth condition excludes the two large-refinement profiles

In the \((6,1)\) multiheaded core chart, suppose first internal refinement has type \((4,1,1)\) or \((4,2)\). Let \(D\) be the minimum internal gap of the core and let \(D'=\max_{i,j\in X}(d(i,j)-D)>0\) be the maximum further gap **within the refined quadruple \(X\)**. This profile is impossible whenever
\[
                        r\ge 2D'+\max(0,D'-1)=3D'-1 .
\]
This bound depends on the internal excess depth of that particular quadruple, not on the full core gaps. It does not assume the anchored highest-high blocks are regular (unlike the immediate interface of C1127). If the condition fails, no new exclusion is claimed. The refined \((5,1)\) case is not treated.

Use the local \(0,D,2D,3D\) scaling from C1125/C1126. Both smaller cluster orders and their decoders are regular perfect by the pole separation part of C1127; on the quadruple each row has regular value, first and second Newton differences in each role's local parameter. Let \(R_A\) be the full degree-three evaluation order on \(X\) for the normalized local low parameter \(\tau_A=(t_A-t_{A,k})/(\varepsilon^D(t_A-t_{A,s}))\), and similarly \(R_B,R_C\). The common diagonal weights after local scaling/anchor normalization have the exact local Lagrange valuations. Write \(\lambda(f)=\sum_{i\in X}\mu_i f_i\).

## 1. Calibrate all low parameters to high enough order in one evaluation order

In the singleton-infinity parameters \(\rho_a=1/(t_a-t_{a,s})\), C1119 proves there is one affine calibration between the roles whose error differences on every core pair have valuation \(\ge r+d(i,j)\). Match one exact origin as well. Since \(\tau_a\) is affine in \(\rho_a\) with coefficient of valuation \(-D\), the calibrated difference \(e_{BA}=\tau_B-\tau_A\) on the core obeys
\[
              \nu(e_{BA,i})\ge r,\qquad
              \nu(e_{BA,i}-e_{BA,j})\ge r+(d(i,j)-D).
\]
Here the notation absorbs the legal affine transformation of \(\tau_B\) (using the constant low row 1) so both affine calibrations are regular units modulo \(\varepsilon\) when expressed in the normalized local chart. Thus first Newton differences within \(X\) have valuation \(\ge r\), second \(\ge r-D'\), and third \(\ge r-2D'\), by the recursive divided-difference identities. Hence, with \(e=r-2D'\ge0\), the calibrated \(\tau_B,\tau_C\) belong to \(\tau_A+\varepsilon^eR_A\). In particular all three evaluation orders already agree by containment plus equal Vandermonde index. This is stronger than pointwise integral values and uses precision of the *pairwise* differences.

## 2. Bound the only potential bad moment and force it regular

Take the \(A\)-role Newton basis \(N_0,N_1,N_2,N_3\) of \(R_A\). The moments of \(N_0,N_1\) are regular, because the local multiple-low blocks with exact anchor(s) are regular after subtracting known smaller clusters, and these first two Newton vectors are ordinary low rows. The last moment \(\lambda(N_3)\) is a unit by exact Lagrange valuation at its last site.

In the first high row of the local \(A\) frame the coefficient of \(N_2\) is a unit and the coefficient of \(N_3\) has valuation at least \(1-D'\): the regular second differences in normalized \(\tau\) share the exact same **residue** across the pure quadruple triples. This follows from C1119's common cubic second Hermite values after the \(2D\) rescaling and affine/anchor chart (the fractional low change has its higher terms carrying a positive factor of \(\varepsilon^D\)); subtracting the affine two-point fit leaves the quadratic coefficient unchanged. The third difference is the difference of two of those second differences divided by a gap of valuation at most \(D'\). Contract the normalized core tensor with the exact two low anchors, leaving this first-high row in the other mode. Its value is regular by the \(r+2D\) bound with two literal anchors and maximum local row scale \(3D\); subtracting smaller clusters gives \(\lambda(H_1)\in O\). Since the other Newton coefficients in this row are regular and the quadratic coefficient unit, it follows
\[
                     \lambda(R_A)\subset\varepsilon^{-\max(0,D'-1)}O .
\]

Now contract with exact anchor in mode A and the two calibrated low parameters \(\tau_B,\tau_C\) in the other roles. This multiple-low contraction is regular (the exterior singleton is killed), and the smaller clusters' terms are regular, hence \(\lambda(\tau_B\tau_C)\in O\) on the quadruple. The product \(\tau_B\tau_C-\tau_A^2\) lies in \(\varepsilon^eR_A\). Our hypothesis \(e\ge\max(0,D'-1)\) makes its functional value integral by the preceding bound. Thus \(\lambda(\tau_A^2)\in O\), making the \(N_2\) moment regular also. We have proved \(\lambda(R_A)\subset O\), without assuming the anchored high3/high3 scaled entry integral.

Finally any \(A\) physical row on the quadruple has integral first three Newton coefficients and has integral \(\lambda\)-value (contract the other two roles with literal anchors, as above). Since \(\lambda(N_3)\) is a unit, its final Newton coefficient is integral also. Same argument in B,C uses the common now-integral functional and shared order. Thus all three scaled codes belong to the common order, its pairing perfect by Lagrange valuations, and the other refined factors already had regular perfect orders. This is exactly the endpoint of C1127 §2, so the common six-site anchored alignment and alternating contradiction apply, for either class of the triple annihilator \(x\).

The condition is a sufficient relative-depth bound: it does not force \(\lambda\) regular when \(r\) is much smaller than the deepest further collision within \(X\). The largest affine core depths outside \(X\) do not enter this particular argument.
