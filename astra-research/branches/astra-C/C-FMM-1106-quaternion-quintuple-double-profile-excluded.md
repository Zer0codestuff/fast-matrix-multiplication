# C1106. The multiheaded two-cluster profile (5,2) is impossible

For a hypothetical characteristic-two division quaternion seven-term approximation with at least two actual residue heads in every role, the only surviving profile is now **\((6,1)\)**. This proof excludes \((5,2)\) using the exact valuation normal form of C1105 and an additional **confluent double-site tangent identity**, replacing C1104's need for three distinct residue levels. Monoheaded charts remain open.

## 1. Recover the double's integral order and anchor the quintuple

Write \(Q\) for the quintuple and \(D_0\) for the double (not the quaternion algebra). Both have common pairwise scalar gaps, all scaled weights have exact within-cluster Lagrange-pole valuations, and all normalized extra penalties vanish by C1105. The double evaluation order is the same in all roles:
\(\mathcal R_D=\{(a,b)\in O^2:b-a\in\varepsilon^d O\}\), where \(d>0\) is the double's common gap.

Pick a core index in \(Q\) and a low row vanishing there in role \(B\). Contract by this plus the constant low row in \(C\), leaving the full scaled \(A\) vector free. Four quintuple terms remain, with exact Lagrange valuations for those four, and the two double weights are unchanged in valuation. The weighted Newton argument of C1099 §2 applies: on four core indices, any potentially singular direction lies in the span of the value, tangent and primitive second column. Indeed the third Newton column may be nonregular only parallel to that second column, since the four determinant is exactly the Vandermonde gap valuation; subtract that multiple and absorb its scalar. The remaining potentially singular direction from the double is its head. All four of these are independent because augmenting the core triple by a double head has \(\eta=0\). The whole contracted vector is regular, so its independent pole directions must vanish, proving integrality of the local double functional **twisted by the chosen low row** on \(\mathcal R_D\). That row is a unit of \(\mathcal R_D\) (its two common residual values are nonzero), hence the untwisted pairing is integral and perfect.

In each scaled mode perform the low-to-high shear making both actual double columns strictly low. Its coefficients are regular because the first divided difference of every scaled transverse column is regular across the double, so one affine polynomial of the level interpolates those two vectors without poles. This does not change any field grade block at its leading order.

Pick now \(k\in Q\), \(J=Q\setminus k\), and exact low anchors \(g_A=t_A-t_{A,k}\) etc. Define the same anchored cross matrices and transformations \(G_B,G_C\) as C1104 §2, forming them only on \(J\). They are regular because the scaled one-low contraction is regular and the removed double contribution is regular by the common order. They are determinant units by exactly the same four-column Vandermonde plus within-\(J\) adjusted weight check. Each high-high residue matrix is the division field pairing for the corresponding anchor; off-diagonal blocks are \(O(\varepsilon^r)\); and low-low mod \(\varepsilon^r\) equals minus the weighted double pairing, which is invertible because both low row spans generate its common rank-two order and each anchor is a unit there.

The transformations align the four \(J\) dyads exactly and satisfy \(g_A G_B=g_B,g_A G_C=g_C\). Thus the omitted term \(k\) is annihilated in all transformed roles by the common low argument \(g_A\). On the double, compare the low-low matrix identities modulo \(\varepsilon^r\); the common perfect pairing and the low maps \(O^2\to\mathcal R_D\), which are isomorphisms, show that the transformed low encoders satisfy
\[
  u_B(G_B^{\mathsf T}x)/u_B(g_B)
   \equiv u_A(x)/u_A(g_A)
   \equiv u_C(G_C^{\mathsf T}x)/u_C(g_C)
       \pmod{\varepsilon^r\mathcal R_D}.
\]
It suffices first to check on low \(x\), then on general \(x\) since double columns are strictly low and the off-diagonal blocks are \(O(\varepsilon^r)\). In more detail \(G_B M_A^{BC}=M_B^{AC}\) reduced to these blocks is equality of contractions against all low \(C\) rows with decoder \(\mu\), so it implies \(u_A(g_A)\,u_B(G_B^{\mathsf T}x)=u_B(g_B)\,u_A(x)\) by perfectness. All anchor denominators are units in the common order. Thus after scaling by those units (absorbed in the integral decoder), the double contribution's full alternator has valuation at least \(2r\) as in C1095.

## 2. Tangent comparison for the difference of the two double columns

Use \(q_a=1+u t_Q^a,p_a=1+u t_D^a\) for the two residue head representatives in mode \(a\), and \(\Delta_a=t_D^a-t_Q^a\ne0\). Let
\(\tau_a=(t_{a,d_1}-t_{a,d_0})/\varepsilon^d\bmod\varepsilon\in K^\times\)
in one fixed labelling \(d_0,d_1\) of the double. In C1093, write the common \(z\) profile in mode \(a\) as \(z_i=\alpha_a R_i+\beta_a^0\), \(R_i=1/(1+ut_i^0)\) and \(\alpha_a\ne0\). Then for an anchor \(i\) at the **other** level \(Q\) the leading normalized quotient difference on the double has transverse coefficient
\[
 \left(\frac{\hbox{normalized projected covector at }d_1
                 -\hbox{normalized projected covector at }d_0}{\varepsilon^{r+d}}\right)_0
   = \frac{\alpha_a u \tau_a}{p_a^2}
\]
in its common \(Fj\) tangent-coordinate chart (view \(D/K\) and normalize the \(u\)-coordinate to 1). Here either left or right quotient gives the same formula. To justify higher precision despite coalescence, the anchor-to-double denominators are units. The first transverse coefficient of the normalized quotient is \(P_A(i,k)\) as in C1093, and after the transverse rescaling the two double columns have regular first divided difference with **exact cubic tangent** C1094 §1. Taking the first difference quotient therefore differentiates the rational residue function \(z_i+\alpha_a/(1+ut)+\beta_a^0+c_A\). This gives \(\alpha_a u/p_a^2\). The terms omitted in the first transverse expansion do not affect that derivative: the operation is a regular rational map of the local \(t,y/\varepsilon^r\) with unit denominators, and after extracting the common transverse factor \(\varepsilon^r\) the remaining correction has coefficients divisible by \(\varepsilon^r\); a difference of two inputs divisible by their scalar gap retains that divisibility under such a map. This argument deals also with arbitrarily high double gaps.

Apply the paired cut to any **two different quintuple anchors** in two roles. Both double terms survive. Their normalized dyad difference divided by \(\varepsilon^{r+d}\) belongs to the limiting five-space; in its tangent at the square head the two projected transverse perturbations are identical by C1092's tangency argument. It follows that \(\alpha_a u\tau_a/p_a^2\) is one common nonzero vector (identified via the common pure field and same transverse complement). Since
\[
 z_D+z_Q=\alpha_a u\Delta_a/(p_a q_a),
\]
we obtain the decisive equality: **\(p_a\Delta_a/(q_a\tau_a)\) is the same element of \(F\) in all three modes.**

## 3. This pins the low maps and the anchored alternator

The high quotient maps of \(G_B^{\mathsf T},G_C^{\mathsf T}\) at residue multiply by \(\beta_a=x_a/x_A\), with \(x_a\) the physical \(j\)-coefficient of \(g_a\). This is C1104's high-high comparison. The exact anchor identities send the chosen low \(g_A\) to \(g_a\) themselves. To verify the same scalar multiplier on the whole low space, use the common double residue algebra \(K[\eta]/\eta^2\), with \(\eta\) represented by \((0,\varepsilon^d)\). For a low input whose \(j\)-coefficient is \(w\in F\), the evaluation is
\[
  \lambda(p_a w)+\eta\,\tau_a\lambda(u w).
\]
Here \(\lambda(f)=\operatorname{trd}(fj)\) is its constant coordinate on \(F=K\oplus Ku\) (indeed \(\operatorname{trd}(j)=1,\operatorname{trd}(uj)=0\)). The core anchor condition gives \(q_a x_a=\kappa_a u\) for \(\kappa_a\in K^\times\), since \(\lambda(q_ax_a)=0\). The unique low \(w_a\) with **normalized double value \(\eta\)** satisfies
\[
 \frac{w_a}{x_a}=\frac{p_a\Delta_a}{q_a\tau_a}.
\]
For explicit verification the zero constant part forces \(w_a/x_a=c\,q_a/p_a\) for some \(c\in K^\times\). The normalized nilpotent coefficient is
\(\tau_a\lambda(uw_a)/\lambda(p_a x_a)=\tau_a c\,q_a^2/(p_a^2\Delta_a)\).
Setting it to one yields the displayed formula. By §2 these ratios agree across the modes. The low maps of the aligned modes send \(g_A\) to \(g_a\), and the input with normalized double value \(\eta\) to its unique counterparts under the order congruence of §1. These two inputs form a basis, since \(p_a/q_a\notin K\). Thus the low maps are exactly the same field multipliers \(\beta_a\) as the high quotient maps at residue.

Finally evaluate the full alternator on the anchored low \(g_A\), any second independent low variable and a high variable. The four \(J\)-terms wedge to zero, the omitted quintuple term vanishes by the exact anchor in all modes, and the double contribution is \(O(\varepsilon^{2r})\) from §1. But the order-\(r\) division calculation in C1104 §3 applies verbatim once low and high maps have the same \(\beta_a\): the exact anchor has no high spill, the second low spill cancels by interchanging the other roles, and the surviving \(\lambda(\beta_A\beta_B\beta_C z(x\partial y+y\partial x))\) is nonzero for some high \(z\). This is the contradiction.
