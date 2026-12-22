# C1119. In the (6,1) chart the six-site core obeys unit Hermite and relative parameter alignment

This strengthens C1107 in the last multiheaded profile but **does not exclude it**. Normalize singleton heads to 1 and both physical core heads to the same \(p=1+u t_0\ne1\) in all three modes via the fixed cyclic isotopy from C1107. All scaled weights are the Lagrange valuations in the core and unit on the singleton. The three scalar-level gap tables agree. Here the leading units of every within-core gap also agree across the three modes in those charts, and every internal second Newton difference equals the actual cubic Hermite vector at residue, not just its projective line. In addition the core parameter charts at singleton infinity agree on pairwise normalized differences to relative precision \(\varepsilon^r\) after one affine calibration.

## 1. Paired tangent differences with one outside anchor and one inside anchor

Use \(t_{a,i}\) for the normalized low levels, \(x_{a,i}=1+u t_{a,i}\), and \(y_{a,i}\) for transverse \(Fj\) coefficients. The common \(z_i\) values of C1093 have one identical affine relation to \(R_i^0=(x_i^0)^{-1}\) in every mode, because the two distinct residue levels \(p,1\) are the same in all modes; denote its common slope by \(\alpha\ne0\). The cubic bend has reciprocal coefficient \(\gamma=\alpha/u\). For any core pair \(k,l\), write \(d=d(k,l)\) for its common gap and \(\tau_a=(t_{a,k}-t_{a,l})/\varepsilon^d\bmod\varepsilon\) for its unit leading coefficient. In a paired cut take its first anchor to be the singleton in mode \(A\), the second anchor \(j\) any other core index in mode \(B\). Both \(k,l\) survive.

On \(A\) the difference of the two normalized quotient factors has leading transverse vector \(\alpha u\tau_A/p^2\) at order \(r+d\), by the exterior-node derivative calculation of C1106 §2 (valid for any pair in the cluster). On \(B\) its leading transverse coefficient at the same order is
\[
  p\,\tau_B\,Y_B(j,k,l),
\]
where \(Y_B(j,k,l)\) is the residue of the scaled transverse second Newton difference of \(y_{B,\cdot}/\varepsilon^r\) on this triple. Indeed the exact uniform slope formula C1093 gives
\[
 P_B(j,k)+P_B(j,l)=x_{B,j}
 \left(\frac{y_{B,k}+y_{B,j}}{t_{B,k}+t_{B,j}}
       +\frac{y_{B,l}+y_{B,j}}{t_{B,l}+t_{B,j}}\right)
 =x_{B,j}(t_{B,k}+t_{B,l})\,y_B[j,k,l].
\]
The two normalized quotient factors have same anchored unit \(u\)-coordinate after removing their gap. In the regular rational normalization as a function of that anchored vector and the already regular first divided coefficient, the remainder after its linear transverse term is \(\varepsilon^{2r}\) times a regular function. Difference across \(k,l\) extracts the further gap because their first divided coefficients differ by \((t_{B,k}+t_{B,l})y_B[j,k,l]\), and the scaled second Newton differences are regular by C1107. Thus no hidden higher-order correction changes the order-\((r+d)\) comparison.

As in C1092, tangent membership in the limiting square-head five-space forces the two coefficient differences identical. Hence
\[
  Y_B(j,k,l)=(\alpha u/p^3)(\tau_A/\tau_B).
\]
Keep the same B inside anchor and use the singleton of C instead of A. Since the pure field, actual residue levels and affine slope \(\alpha\) are shared, this yields \(\tau_A=\tau_C\) for the given pair. Cycle the choice of inside mode to get equality of all three leading gap units. Consequently \(Y_B(j,k,l)=\alpha u/p^3=\gamma u^2/p^3\) in every mode and triple. This is the actual cubic Hermite coefficient for \(\gamma/(1+ut)\) at a pure repeated core level.

## 2. Relative precision of the core levels after putting the singleton at infinity

Use \(t_{a,s}\) for the actual singleton parameter in role \(a\), and \(\rho_{a,i}=1/(t_{a,i}-t_{a,s})\) for core nodes. For fixed different core indices \(i,k,l\), in the full role \(A\) primitively annihilate the three core columns \(I=Q\setminus\{i,k,l\}\), where \(Q\) is the six-index core. In the other two roles choose the low roots \(k\) in B and \(l\) in C. Only \(i,s\) survive. Both scalar products have **valuation zero**: on \(i\) the exact within-core Lagrange valuation cancels the three exterior factors of the A evaluation and the two low gaps; on \(s\) use the unit singleton weight, \(\eta=0\) for pure triple with exterior singleton, and the two unit low evaluations. The resulting two-term scalar is \(O(\varepsilon^r)\) because two arguments are low in the scaled tensor. Swap the root assignments \(k,l\) and eliminate the same singleton scalar. It follows that
\[
 \frac{(t_{B,i}-t_{B,k})/(t_{B,s}-t_{B,k})}
      {(t_{C,i}-t_{C,k})/(t_{C,s}-t_{C,k})}
 \equiv
 \frac{(t_{B,i}-t_{B,l})/(t_{B,s}-t_{B,l})}
      {(t_{C,i}-t_{C,l})/(t_{C,s}-t_{C,l})}
 \pmod{\varepsilon^r}.
\]
All displayed outer ratios are units: elimination divides by the matched valuation of the two low gaps, as guaranteed by C1107. The numerator within a role equals \((t_{a,i}-t_{a,s})(\rho_{a,i}-\rho_{a,k})\) up to the common sign convention (irrelevant in char2). Therefore for fixed i the ratio of \(\rho\)-differences between roles B,C is independent of the other endpoint modulo \(\varepsilon^r\). Symmetry on the endpoint pair and connectivity of the complete core graph force a single unit calibrator \(\theta_{BC}\), with
\[
  (\rho_{B,i}-\rho_{B,k})-\theta_{BC}(\rho_{C,i}-\rho_{C,k})
      =O(\varepsilon^{r+d(i,k)}) \quad\text{for all core pairs}.
\]
In the fixed common residue normalization §1 also gives \(\theta_{BC}\equiv1\bmod\varepsilon\). One may calibrate the common affine origins by one chosen core level.

This is strong first-divided coordinate alignment but not automatically equality of six-site interpolation orders: higher divided differences can consume the relative precision when the core has high or uneven collision depths. The core row lattices still have rank four. No claim is made that their weighting function is regular on an entire common rank-six order or that a rank-three anchored cross matrix can simply be inverted over the DVR. These are the remaining interfaces.
