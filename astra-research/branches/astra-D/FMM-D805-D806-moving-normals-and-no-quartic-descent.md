# D805/D806 — Moving normal covectors rule out quartic descent in all mixed null directions

At the balanced Strassen-square point of the real rank-49 Brent variety, use second-moment (Phi=\sum_t\|A_t\|_F²\|B_t\|_F²\|C_t\|_F²) and the setting of D795–D800. **New scope:** for *every* direction in the four D797 mixed null families, including their algebraic rank-drop strata, there is no negative Taylor coefficient through degree four along an exact smooth Brent arc. The same holds for pure conditional directions that, per controlled digit, are common conjugations plus arbitrary physical rotations constant on each of three balanced atom cohorts. This goes beyond D800's generic-but-all-orders result and D797's unconditional cubic statement. Arbitrary unbalanced pure conditional directions on their exceptional rank-drop sets are not covered. No full local minimum, and no claim against later orders in the rank-drop strata.

## 1. Three invariant one-digit normal covectors

Use the rational coordinate pullback of D795 with (S=P^TP). Let (J) be the one-digit Brent Jacobian in ordinary displayed coordinates, and write (g_C=(1/2)\nablaPhi_C) for the objective restricted to a cohort C (other atom gradients zero). Partition the native labels into (S_0=\{0\}) (special), (S_1=\{1,2,6\}), (S_2=\{3,4,5\}) (opposite cyclic classes of the remaining six). I solve independently for exact Q tensors (Y_a) satisfying
```
J^T Y_a = g_(S_a),   D_common^T Y_a = 0.
```
The second equation is invariance under the differential of simultaneous common conjugation on all three physical matrices by the one-generator metric-orthogonal group; explicit generator (H=left[\begin{smallmatrix}-1&-2\\2&1\end{smallmatrix}\right]) satisfies (H^TS+SH=0). The common conjugations used below are (S)-orthogonal in the identity component, so first-order invariance integrates to exact invariance of (Y_a) under their dual action. The systems (148 constraints each) have exact rational solutions; the replay gives their coefficient lists. Thus (Y=Y_0+Y_1+Y_2) is another allowed base normal of D795, now common-conjugation invariant. So is (Y_R=Y_1+Y_2) for the aggregate non-special cohort. At the square center use (Y⊗Y). The exact full normalized tangent Hessian is recomputed with this **different** normal covector and again has inertia **(99,0,54)**. This check is needed: the constrained quadratic on arbitrary, possibly nonintegrable Zariski tangents could depend on the normal choice.

## 2. Analytic moving covectors on exact flat arcs

For a metric-orthogonal physical (g), write (gY) for its dual action (inverse transpose of each leg action). It gives the corresponding normal along the rotated single-digit formula because Φ is invariant under that rotation and the Brent equation is covariant. The product derivative factorizes for every atom of the larger tensor tape, so sums of tensor-product covectors give exact ambient derivatives as follows. In these formulas all orbit families are the exact flat ones of D797/D800, not newly defined partial formulas.

- **Pure grouped/common rotations.** For controlled outer label (i∈S_a), take the inner physical gauge of the form (g_a R_i), with arbitrary orthogonal triple (g_a) constant on the cohort and a common inner conjugation (R_i) depending arbitrarily on (i). Use
  [
  Λ=\sum_a Y_a⊗(g_a Y).
  ]
  On a term with outer label i, the restrictions of the two wrong cohort covectors to the corresponding derivative on the outer factors vanish. The correct (Y_a) gives the outer gradient; the exact inner gradient comes from ((g_aR_i)Y=g_aY) by common-conjugation invariance. This contains all pure e⊗W plus V⊗f directions after absorbing uniform rotations in a global gauge, and also two independent balanced-cycle offsets instead of only the special offset. Digit-swapped statement is identical.
- **Mixed I.** Inner common conjugations conditional on the outer label fix the inner special term; outer gauge g acts on the inner special-label fiber. Put
  [
  Λ=Y⊗Y_R+(gY)⊗Y_0 .
  ]
  On non-special inner labels, common conjugations preserve both inner cohort normals and (Y_0) gives zero derivative; on the special inner label the outer (gY) gives the needed gradient and (Y_R) gives zero.
- **Mixed III.** Inner non-special outer-label fibers have common conjugations, inner gauge (g_0) acts on the special outer-label fiber, and an outer common conjugation acts on the special inner-label fiber, changing only non-special outer labels. Put
  [
  Λ=Y_R⊗Y+Y_0⊗(g_0Y).
  ]
  The outer additional common conjugation leaves (Y_R,Y_0) invariant; the inner common conjugations preserve Y and the special outer-label change is represented by (g_0Y). Swapping the two Kronecker digits gives the other two mixed families, just as in D797. The support-disjoint exactness of these families is checked in D797/D800; moving covectors do not grant any additional integrability assertion.

Thus along each specified exact constant-cost arc (y(t)), the covector (Λ(t)) is analytic and (
ablaPhi(y(t))=2J_{y(t)}^TΛ(t)) in *all* ambient coordinates. It starts at the same normal (Y⊗Y) for each family. Global orthogonal and scaling directions, if present, can be removed or restored by exact symmetry without changing the objective or argument. All structures are exact formal identities in the physical covariance and cohort restrictions. Independent rational replay exercises all three cases at finite nontrivial Cayley rotations with 7,056 coefficient derivative checks.

## 3. No quartic descent in these directions

Let (x(t)) be any exact (C^4) Brent arc with initial velocity in one of these families. Choose the exact flat companion arc (y(t)) with the same velocity and the just-proved moving normal. Then (x(t)-y(t)=t²d+O(t³)), with (d∈\ker J_0) by their common quadratic Brent equation. For each t put (mathcal L_t(z)=Phi(z)-2\langle Λ(t),F(z)-T\rangle) with F the Brent map. Along both exact points (mathcal L_t=Phi), and (
ablamathcal L_t(y(t))=0) exactly. Taylor in (z) gives for the quartic coefficient of (Φ(x(t))−Φ(y(t))) precisely the center quadratic form (Q_{Y⊗Y}(d)), because the moving normal and Hessian converge to the center values and (delta z=O(t²)). It is nonnegative by the exact recomputed inertia. This avoids having to bound an unknown third jet of the descending candidate or assume generic blow-up rank. If (d) lies in the Hessian radical again, this coefficient is zero and this note makes no further conclusion.

Replays: base cohort normals `verify_D805_common_rotation_normal_split.py` SHA `0fdfe83bd8d81ae15a780a1869554f3c746bfcd6d744e4f6ab77e0b0a67c7eae`, JSON `01bd1a9144922e26a888e791364925eebdf7ce8dc3547eb1fdfa8040a113f1c5`; recomputed Hessian `verify_D805_rank49_invariant_normal_Hessian.py` SHA `eb1bcac25efcc6b2e891547eec629fad62b32c9d9bac9210096a7ad8f7a02c75`, JSON `b9d5f880a716629246d0a7f09ee40a55eebc42b9583c19f016cb1435f1919a5e`; exact moving normal replay `verify_D806_moving_rational_normals_at_exceptional_arcs.py` SHA `3283d91cc98ec65bce412b4976f4ffb17b3009fe2aaeaf6e4023823c945dc7a9`, JSON `4dbc050ee9334963f9d9d8eabbcf2e2f285a6a01a2080da26d7a5ed8024740df`. Local only.
