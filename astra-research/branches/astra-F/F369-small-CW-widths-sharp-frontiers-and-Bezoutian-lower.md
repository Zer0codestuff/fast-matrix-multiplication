# F369 — Small big-CW widths: exact all-power frontiers; a Bezoutian projector lower

At min count (w+2)^h, let the Laurent/bias parameter be as in F365, i.e. polynomial base-field factors after clearing a worst-term pole, then aggregate \(C_w^{\otimes h}+O(t^k)\). The full tensor or its unit + all generators restriction has the same answers:

* **Width 2, canonical nonalternating form in characteristic two:** put \(s=\lceil k/2\rceil\). For all powers the pole is exactly \(h(k+s)\) at \(k\ge2\) over every char-two field. At \(k=1\) it is \(3h\) over \(\mathbf F_2\), \(2h\) elsewhere. The alternating width-two form instead has exactly \(2hk\) throughout characteristic two.
* **Width 1, all fields:** if the base field contains a nontrivial cube root of unity the exact pole is \(2h\lceil k/3\rceil\). Otherwise it is \(2h\lceil k/2\rceil\), except over \(\mathbf F_2\) where it is \(h(2\lceil k/2\rceil+1)\). “Nontrivial” is literal: in characteristic three there are no such distinct roots. This includes all powers and is not interpolation on one fixed factor's curve.

Thus the width-one and width-two exceptions left by F365 are resolved in char two; here w=2 odd-characteristic generality is not asserted. Leading-order and bias-pole frontiers are not tensor rank, numerical exponent, or MM exponent claims.

### 1. Width two: a formal Jacobian forces actual projector poles

In char two for canonical \(B=I_2\), use \(v=x_1\) and \(u=x_1+x_2\) so \(u^2=0\), \(v^2=uv=z\), with z annihilating the radical. In a length \(4^h\) tape, normalize the unit, use the actual projectors and the cyclic basis indexed by one of \(1,u_l,v_l,z_l=v_l^2\) per factor, as in F365. In this basis the relations at all joint nodes are
\[
 P_l=u_l^2-\sum_\alpha a_{l,\alpha} X^\alpha,\qquad
 Q_l=v_l^2+u_lv_l-\sum_\alpha b_{l,\alpha}X^\alpha,\qquad
 v_t(a_{l,\alpha}),v_t(b_{l,\alpha})\ge k.
\]
A profile has zero constant part in all its \(u_l,v_l\). The first relation gives \(v_t(u_l)\ge s\); if \(v_t(v_l)<s\), then the least term \(v_l^2\) in the second relation would have valuation \(<k\), contradiction. Every P-Jacobian row at each node has valuation ≥k because \(d(u_l^2)=0\), every Q row ≥s since its derivatives in the targeted factor are \(v_l,u_l\). Thus the Jacobian determinant at each node has val≥\(h(k+s)\).

To connect that determinant to an actual projector, not just a geometric Jacobian, fix a joint node \(\xi\) and form the 2h×2h telescoping divided-difference matrix of the relations \((P_l,Q_l)_l\) between coordinates X and \(\xi\), keeping the not-yet-differenced coordinates variable. Its determinant \(D_\xi(X)\) is a polynomial over the valuation ring. At any other joint node η each row dotted with \(\eta-\xi\) vanishes, so \(D_\xi(\eta)=0\); at ξ it is the actual Jacobian determinant \(J(\xi)\). Modulo t the nodes tend to zero and the relations reduce to the target quadrics. The difference-quotient blocks then give determinant \(\prod_l u_l v_l\): in each factor the P row is \((u_l,0)\), and the Q row is \((v_l,v_l)\) when telescoping u first, v second. Acting on the original e, this gives the nonzero socle basis vector modulo t. Therefore \(D_\xi(A)e=J(\xi)P_\xi e\) is a vector of valuation zero. In particular J did not vanish, and the bound on the actual projector entries forces \(b\ge v_t(J(\xi))\ge h(k+s)\). This direct Bezoutian argument does not assume the perturbation preserves multiplication or any of the displayed quadratic relations other than their cyclic-basis form. It can apply to other complete-intersection algebras when the specialized Bezoutian has nonzero socle image. In the alternating width-two case the target is \(u_l^2=v_l^2=0\), with socle \(u_lv_l\); both derivative rows per factor then have val≥k, proving \(2hk\).

### 2. Width two: matching near spectra, including a binary-specific initial step

For k≥2, \(s<k\). Put \(a=t^s,\ \epsilon=t^k,\ c=a(a+\epsilon)\). Use four points defined by \(u\in\{a,a+\epsilon\}\), \(v=u\eta\), \(\eta\in\{0,1\}\) and z=v². In basis \((1,u,v,z)\), pointwise multiplication reads exactly
\[
 u^2=\epsilon u+c,\quad uv=v^2=z,\quad uz=vz=\epsilon z+cv,\quad
 z^2=(\epsilon^2+c)z+\epsilon c v.
\]
Since \(v_t(c)=2s\ge k\), this is correct to \(O(t^k)\). The inverse eval cost is ≤\(k+s\): recover constant and u coefficients from the two \(\eta=0\) nodes (difference \(\epsilon\)); subtract those values from the matched \(\eta=1\) nodes, divide by the nonzero \(u\)'s (pole s), and recover remaining coefficients by a second linear interpolation on u (pole k, applied to this **raw difference** branch, with no first-branch interpolation cost in it). All denominators require only truncation of regular series after clearing poles. Tensor this construction for h copies. For k=1 over F₂ use F364 for the additional lower and matching classical upper; over larger fields use F363. For alternating B, use each of u,v on the two nodes \(0,t^k\) independently, giving upper \(2k\) and correct bias; the direct product gives all powers. This matches the derivative proof and does not conflate the alternating and canonical tensors.

### 3. Width one: exact dependence on cube roots in the base field

Here the algebra is \(K[x]/x^3\). A tape near its hth tensor power gives at joint profiles \(g_i\) the cyclic-basis equations \(g_i^3=\sum_\alpha c_{i\alpha}g^\alpha\) with coefficients \(O(t^k)\). All profiles have val≥\(\lceil k/3\rceil\) directly. If the field has three distinct cube roots, use the three \(t^{\lceil k/3\rceil}\)-scaled cube roots as eval nodes. The relation is \(X^3-t^{3\lceil k/3\rceil}\), and each Lagrange pole is \(2\lceil k/3\rceil\). A product of squared profiles in h positions gives the matching arbitrary-tape lower by one projector cost.

If no nontrivial cube root exists and the characteristic is not three, \(a^2+ab+b^2\) has valuation \(2\min(v(a),v(b))\) for any two regular profiles not both zero: reduction after scaling cannot give a nontrivial cube root ratio, and a ratio 1 would give \(3\ne0\). For any pair of distinct joint profiles, choose a coordinate at their least difference valuation δ; the difference of the cubic relations gives
\[
  \delta+2\min(v(a),v(b))=v(a^3-b^3)\ge k+\delta.
\]
Thus both-coordinate minimum ≥s, and necessarily δ≥s. In char three replace the exact left side by \(3\delta\), with the same conclusion. Center every slice on one joint profile, preserving all specialized targets. The centered profiles now have valuation ≥s. Over F₂, \(X(X-t^s)\) has profile valuation ≥\(2s+1\), while over other fields \(X^2\) has ≥\(2s\). The product of h such tests tends to the nonzero socle operator, proving the asserted lower. Over fields other than F₂ the matching three nodes are scalings with sum zero: use \(-1,0,1\) in odd characteristic, or \(a,b,a+b\) for distinct nonzero a,b in characteristic two. They are simple and all pair differences of valuation s, and the absent quadratic coefficient ensures bias order ≥2s. Over F₂ take the nonzero part of the additive subspace \(t^s\langle1,t\rangle_{\mathbf F_2}\), whose polynomial is a linearized quartic divided by X (again no quadratic coefficient), with matching pole \(2s+1\). Tensoring realizes the lower in all cases. Width one consequently distinguishes extension by cube roots, the absolute integer first order, and any fractional complex analytic precision exponent.

### Reproduction and prior

Run python3 f369-replay/verify_nonsplit_binary_CW_width2.py for 99 binary orders, 6,336 exact product evaluations, and 1,584 exact Jacobian/Bézout selector evaluations. F367 independently supplies the width-one binary nilpotent-pole fixture. Bezoutian evaluation/selectors and complete-intersection duality are classical; the proof above derives directly the exact selector needed rather than invoking a generic perfect-intersection assumption on the unknown tape. For general multivariate Bezoutian context see [Scheja–Storch, *Über Spurfunktionen bei vollständigen Durchschnitten*](https://doi.org/10.1515/crll.1975.278-279.174). The new deltas under review concern these sharp minimum-cap Laurent frontiers and the relevant actual projector cost. No absolute novelty or publication claim.
