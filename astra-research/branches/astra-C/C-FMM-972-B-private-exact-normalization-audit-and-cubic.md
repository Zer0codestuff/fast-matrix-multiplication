# C972 — private exact lower: normalization audit and cubic improvement

Local only. Audited ../astra-B/sparse-cycle-amplification/MULTILANE-PRIVATE-EXACT-ALL-FIELDS-NORMALIZATION-LOWER.md SHA e49aa14f6dd9debd2ab32275aefef72362410e9eca5a1b2e359c24770338cbe5, especially §2. **PASS** in the stated projected private matching model. The same proof with a stronger projective certificate gives \(k+d\le3^{d-1}\), improving the constant in its all-field logarithmic excess bound. Its Frobenius improvement in fixed positive characteristic is unaffected. Not an unconditional ordinary tensor rank claim.

## 1. Audit of the finite normalization and degree argument

The difference between \(\beta_i\) and a basis lift of the desired output is in the feature coefficient kernel, so the \(k\) rows \(\beta_i\) together with its \(d\) basis rows remain independent. Projected features with \(x_j=0\) would give a zero evaluation column (rank-one scalar blocks vanish at width \(w\ge3\)); the independence already rules them out when \(r=k+d\). For each row \(i\), choose the one avoiding linear \(\ell_i\) only after extending to an algebraically closed infinite coefficient field. Its zeros among the chosen feature columns enjoy \(\beta_{ij}=0\), not merely \(P_i=0\). The squared equation on an integral projective component makes the rational section integral in each normal local trivialization of the pulled-back line bundle, so regular. On components with denominator identically zero choose the zero section. Evaluating at feature points on arbitrary normalized components, then dividing by a common nonvanishing homogeneous form, gives exactly the original matrix of rows up to invertible column scaling. The possible multiplicity of normalized points above a feature cannot alter the value because for \(\ell_i\ne0\) it is the quotient, and when \(\ell_i=0\) the identity of squares forces zero in the residue field.

The complete system of \(\nu^*\mathcal O_Y(1)\) is globally generated and the original linear subsystem factors the normalization itself; thus the complete-system map is birational onto a nondegenerate image of degree \(\deg Y\) by top intersection of the same bundle. Its number of sections is at most \(\deg Y+\dim Y\) by the minimum degree bound. Finite normalization is available for projective varieties over a field. In the weighted cutting tree choose a combination nonzero on every current component not contained in the common zero set; this is a finite collection of exclusions. Degree times (cut degree) raised to dimension cannot increase, and all actual target components occur among terminals (by irreducibility and maximality, independently of branches repeating). No non-reduced or positive-characteristic issue seen.

## 2. Improve the quartic equations to cubic equations

For a fixed \(i\), use **all** its scalar-quotiented coordinates \(L_a(x)\), linear in features \(x\), not just one generic linear combination. The identities of §1 of the source construct homogeneous quadratic polynomials \(Q(L),P_a(L)\) with
\[
                 \beta^2=Q(L),\qquad \beta L_a=P_a(L)
\]
on the feature points. Since every \(P_a\) is a quadratic in these exact coordinates, write \(P_a=\sum_b L_b R_{ab}(L)\) with linear \(R_{ab}\), and put \(C_a=\sum_b P_bR_{ab}\). Impose the following homogeneous cubic equations for this \(i\):
\[
            P_a L_b-P_bL_a=0 \quad\text{for all }a,b,\qquad
            C_a-Q L_a=0 \quad\text{for all }a.
\]
True feature points obey them: \(C_a=\beta P_a=\beta^2 L_a\). On any integral component of the common zero set for all \(i\), where some \(L_a\) here is nonzero generically, form the rational degree-one section \(\beta=P_a/L_a\). The first cubics give \(\beta L_b=P_b\) for all \(b\). Then \(C_a=\beta P_a=\beta^2 L_a\) and the second cubic gives \(\beta^2=Q\). Thus normalization is regular exactly as before. If all \(L_b\) for this \(i\) vanish identically, take zero. At an individual feature where some \(L_b\ne0\) the recovered value is \(P_b/L_b\); where all vanish, \(Q(L)=0\) (homogeneous in the \(L\)'s), hence every local extending root and every true \(\beta\) is zero. This also handles a feature lying on more than one component. No claim is made that the cubic scheme equals the original rank-one image: only existence of the normalized scalars is required.

The degree-weight argument now uses \(3^{\dim Y}\) rather than \(4^{\dim Y}\), and \(\deg Y+\dim Y\le(\deg Y)3^{\dim Y}\). The same evaluation rank lower \(k+d\) gives the promised \(k+d\le3^{d-1}\). The cubic degree is independent of \(w,d,k\); coefficients are unrestricted but live in the chosen field. The model still only counts exact private gates once crossed positions are given independent corrections.
