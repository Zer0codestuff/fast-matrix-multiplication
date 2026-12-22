# C1232. Exceptional two-dimensional lane: full precision too

Extend C1231 §3 to the other permitted exceptional shape \(d_{j0}=2\). Thus at the one-slack boundary \(\delta=r+q-4n=1\), if q≥2, **every** C-shared primitive summand has pole at least the approximation order \(m\), no matter whether the exceptional lane has \(d_{j0}=1\) or 2. B-side transpose works independently.

The extension uses the *moving* local short line, not just its reduction. Because \(d_{j0}=2\), the widthwise complement \(H_{j0}=0\), and the saturated local space \(P_{j0}(t)\) is a line L(t) (zero original projected short dimension and exactly one excess local). Choose a primitive generator \(p(t)\) and fixed basis coordinates of \(B_{j0}^*\) so the primitive exceptional restrictions of all normalized shared dual basis vectors reduce on the chart \(x\ne0\). Normalize each restriction by its unit x, so in these coordinates it has form \(\xi_i=(1,y_i)\). C1231 proves these restrictions all reduce to the same nonzero direction and good-width coordinates are O(t^m).

On exceptional width, each contracted approximant is one dyad after the local quotient by L(t), since the covector selects a single shared product. Its native comparison in \((A/L(t))\otimes C_{j0}\) has columns the images of \(u_1=e_1\otimes(1,y_i)\) and \(u_2=e_2\otimes(1,y_i)\), with error O(t^m). The exterior product of the two comparison columns is therefore O(t^m). Wedge with the primitive p(t) to get \(p(t)\wedge u_1\wedge u_2=O(t^m)\) in \(\bigwedge^3 A\) (equivalently, use a DVR split complement of L). The elementary unit change of B dual coordinates sending (1,y_i) to (1,0) shows precisely
\[
  p_{12}(t)-y_i p_{11}(t)=O(t^m),
  \qquad
  p_{22}(t)-y_i p_{21}(t)=O(t^m).
\]
Since p is primitive and its reduction belongs to the plane \(K^2\otimes \xi_i(0)\), at least one of \(p_{11},p_{21}\) is a unit. Dividing the appropriate equality by this fixed unit makes **all** y_i congruent modulo t^m, proving the same precision alignment as in the dimension-one case. Choosing the primitive dual scalings along this common unit chart, pairing against the primitive shared B columns gives every inverse-basis valuation \(s_i\ge m\) (q≥2), as before. In the limit each selected contraction has rank one, not zero, because subtracting one short dimension from the rank-two native contraction cannot annihilate it. Thus each original slot has actual primitive pole ≥\(s_i\).

Only the exceptional-lane precision step is new; does not increase the scope beyond the exact one-slack whole-support architecture. No general pole result for arbitrary width-eight border-25 tapes.
