# Every locally minimum-volume enclosing box in three dimensions has an isolated three-edge contact certificate

## 0. Statement, significance, and prior art

Let K be a compact full-dimensional convex polytope in three dimensions. At an orthonormal frame (u,v,w), take its tight rectangular enclosing box, whose widths are the differences of the extreme projections onto these three axes. An **edge-face contact** means that a specific edge of K lies in a given face of the enclosing box. Two contacts count separately when either the hull edge or the box face differs. Edges shared by two adjacent box faces may therefore count twice. No generic-position, simpliciality, or unique-optimum assumption will be made.

**Theorem.** Every local minimum of the tight box volume has at least three distinct edge-face contacts, of which two lie on adjacent box faces. In fact there are three such contacts whose orthogonality equations have the local minimizing frame as an isolated solution, with the first two contacts on adjacent box faces having linearly independent infinitesimal rotation constraints. Consequently every locally minimizing frame belongs to a finite exact enumeration based on triples of hull edges, including in degenerate configurations; there are O(E^3) candidate frames for a hull with E edges (up to signed axis permutations), obtained by solving linear or quadratic equations on a circle. For rational input these isolated directions are real algebraic of uniformly bounded degree. The assertion is for full-dimensional polytopes. Lower-dimensional input has zero minimum volume and is a separate elementary case, not a three-contact assertion.

This proves Jukka Jylänki's 2015 Conjecture 7.1, including his proposed stronger statement about all local minima, and supplies a stronger isolated-certificate property. His practical geometry algorithm enumerates triple-edge configurations; his manuscript expressly left its optimality dependent on that conjecture, noting unsuccessful attempts to find a counterexample. Our proof resolves this missing geometric premise, not the numerical accuracy or completeness of a specific implementation. In particular it provides no measured runtime or GPU advantage and does **not** improve O'Rourke's established cubic worst-case running time. No floating-point optimization, input sampling, or numerical conjecture is used.

Primary references and scope checks:

* Joseph O'Rourke, *Finding Minimal Enclosing Boxes*, International Journal of Computer & Information Sciences 14 (1985), [author's manuscript](https://www.science.smith.edu/~jorourke/Papers/MinVolBox.pdf). Establishes two adjacent edge contacts and an exact cubic algorithm. The present theorem proves a stronger contact and local-isolation certificate; we do not need his two-contact lemma.
* Jukka Jylänki, *An Exact Algorithm for Finding Minimum Oriented Bounding Boxes*, 2015, [author's manuscript](https://clb.confined.space/minobb/minobb.html), Section 7, Conjecture 7.1 and the ensuing paragraph on local minima, Sections 3 and 5 for the edge-configuration enumeration. This is the exact named target.
* Barequet and Har-Peled, *Efficiently Approximating the Minimum-Volume Bounding Box of a Point Set in Three Dimensions*, [arXiv:2512.12391](https://arxiv.org/abs/2512.12391), concerns (1+epsilon)-approximation, not the exact local-minimum contact theorem.
* Current [Open3D tensor API documentation](https://www.open3d.org/docs/latest/python_api/open3d.t.geometry.OrientedBoundingBox.html) and its [kernel documentation](https://www.open3d.org/docs/latest/cpp_api/namespaceopen3d_1_1t_1_1geometry_1_1kernel_1_1minimum__obb.html) explicitly refer to the Jylänki method; the [author's MathGeoLib source](https://github.com/juj/MathGeoLib/blob/55053da5e3e55a83043af7324944407b174c3724/src/Geometry/OBB.cpp) is an existing implementation, not a new benchmark here. CGAL's oriented bounding-box function [documentation](https://doc.cgal.org/latest/Optimal_bounding_box/group__PkgOptimalBoundingBox__Oriented__bounding__box.html) describes an approximation. A current package calling a heuristic exact is not itself a proof of the conjecture or a statement about finite precision.

Prior-art search 30 December 2026 before and after the proof: both Jylänki/OBB and generic three-edge/edge-face contact phrasing, 2025–26 arXiv, GitHub implementations and Hexagon literature; no equal-scope mathematical proof of the conjecture or stronger local-isolation property located. The strongest direct exact reference remains the two-contact theorem and cubic algorithm; the 2015 author's manuscript labels the three-contact result a conjecture. This is ordinary abstract convex geometry, with no physical planning, targeting, collision-control, or application-specific claim.

## 1. Widths, weak stationarity, and motion preserving existing contacts

Write the frame columns as u_i, and define the tight widths

    L_i = max_{x in K} x dot u_i - min_{y in K} y dot u_i > 0.

The strict positivity follows from full dimension. Minimize log volume F = sum_i log L_i, which has the same local minima as volume. Every orientation gives an immediate tight box; it suffices to study frames. At the proposed local minimum rotate coordinates so u=e1, v=e2, w=e3 and let L_1,L_2,L_3 denote the widths there. Signed axis flips and relabeling may freely change which adjacent face is called first; only the axes matter in orthogonality constraints.

For each axis i, the difference between any point of the positive exposed face and a point of the negative exposed face belongs to a compact convex difference face D_i of K-K. For a first-order frame rotation of angular velocity omega we have u_i'=omega cross u_i. Because each width is the maximum of finitely many linear functions in its direction, its one-sided directional derivative is the maximum over its currently exposed difference face D_i of p_i dot (omega cross u_i). This can be seen directly: every other vertex-pair projection has a positive gap (unless it is also exposed), so for sufficiently small displacement any maximum is achieved by an exposed difference on the relevant side, and the derivative is the maximum of the finite exposed slopes. Equivalently allowing convex combinations does not change that maximum. The directional derivative of F is therefore the support function in direction omega of the compact convex set

    G = sum_{i=1}^3 { u_i cross (p_i/L_i) : p_i in D_i }.

A local minimum has all one-sided directional derivatives nonnegative; if 0 were not in G, strict separation from the compact convex set would give a direction with strictly negative derivative. Thus there exist p in D_1, q in D_2, r in D_3 (not necessarily differences of extreme vertices, but actual differences of two points in their exposed faces) such that

    e1 cross (p/L1) + e2 cross (q/L2) + e3 cross (r/L3) = 0.

Using the axis-coordinate identities p_x=L1, q_y=L2, r_z=L3, define

    a = p_z/L1 = r_x/L3,
    b = q_z/L2 = r_y/L3,
    c = p_y/L1 = q_x/L2.                        (1)

Since all points lie in the tight box, the absolute value of any coordinate difference is bounded by the corresponding width. The two expressions of each of a,b,c give, for example, |a| <= min(L3/L1,L1/L3) <= 1, and similarly

    |a| <= 1, |b| <= 1, |c| <= 1.                (2)

This weak stationarity is essential: a local minimum need not have smooth widths in an arbitrary direction, and choosing just one endpoint of an exposed edge would not justify (1).

An edge-face contact on either face normal to axis u_i imposes the homogeneous linear orthogonality equation u_i dot E=0, where E is any nonzero vector parallel to the contacted hull edge. Its derivative in omega is omega dot (u_i cross E). If a continuous nearby frame curve satisfies all these equations from the original tight box, every originally exposed face of K remains exposed on its original side for sufficiently small displacements. Indeed, if the exposed face is a vertex, the strict gaps to all other vertices persist. Otherwise it is a segment or polygon; its edge graph is connected, and retaining all original edge orthogonalities makes the projections of every vertex of that exposed face equal along the curve. Strict gaps to all vertices not in it persist by finiteness. This applies to both opposite faces of every axis, including hull facets coplanar with box faces and shared edges. Consequently along a contact-preserving curve the actual widths are the smooth fixed-vector projections

    L_1(t)=p dot u(t), L_2(t)=q dot v(t), L_3(t)=r dot w(t),    (3)

using the very same selected differences from (1), which need not be unique. Locally these expressions remain strictly positive. In particular a rotation about a fixed box axis is a strict descent direction at a stationary point if it preserves all original contacts: the fixed-axis width is constant, and for either other axis, its width along this rotation is a fixed-vector sinusoid L satisfying L''=-L, so (log L)'' = -1-(L'/L)^2. The smooth restriction of F has derivative zero at the local minimum but strictly negative second derivative, impossible. This is a genuine two-sided small frame variation.

## 2. A local minimum must have a regular adjacent pair

If there are no contacts on differently oriented box faces, all contacted edges lie on faces normal to one axis (or there are no contacts at all). A rotation about that axis retains all of them, contradicting the preceding strict descent. Thus a local minimum has an adjacent pair of edge-face contacts (one on each of two differently oriented faces).

We need a little more: some adjacent pair has linearly independent infinitesimal orthogonality constraints. Suppose not. Relabel axes to have contacts on the x and y faces. Their tangent constraint normals are e1 cross E and e2 cross H, nonzero vectors in the yz and xz planes, respectively. If dependent, both must be parallel to e3. This forces every contacted x-face edge direction E to be parallel to e2 and every contacted y-face edge direction H to be parallel to e1, by pairing each with an edge on the other axis. There cannot be a third-axis contact, because its tangent constraint normal is a nonzero vector in the xy plane, independent of e3, contradicting the assumption. Now rotate around e2: this retains the x-face contact equations (those edges parallel e2), and also every y-face equation (the second normal is fixed). It preserves all existing contacts, since there were no z-face contacts. Again the strict logarithmic curvature in Section 1 contradicts local minimality. This covers parallel directions, repeated hull edges on box faces, and redundant linear constraints, without any genericity condition. We have proved existence of a regular adjacent pair.

## 3. Negative second variation on a smooth two-contact curve

Choose a regular adjacent pair on the first and second axes. Write their edge vectors as E=(0,E_y,E_z) and H=(H_x,0,H_z). The two constraints are independent, so by the implicit function theorem they cut out a smooth real analytic one-dimensional local family of frames through the proposed orientation. The frame space SO(3) is a real analytic manifold (local exponential or quaternion coordinates suffice).

We show that this curve cannot preserve **all** the existing edge-face contacts at a local minimum. For this section assume that it does, on a sufficiently small neighborhood, so the exact width formula (3) holds. This assumption is automatic when the box has just the chosen two contacts; later it will also establish local isolation by a third contact.

If E_z=0, then E is parallel to e2; independence implies H_z != 0. A small rotation around e2 satisfies both selected equations, and by local uniqueness of the regular one-dimensional curve is precisely that curve as a local family. By the assumption it preserves all existing contacts, contradicting the fixed-axis descent of Section 1. The H_z=0 case is symmetric (rotate around e1). Both zero would contradict regularity. Thus only the case E_z H_z != 0 remains.

Normalize the edge directions to

    E=(0,beta,1), H=(alpha,0,1),

with arbitrary real alpha,beta, including zero and either sign. Let omega(t) be the actual angular velocity of the analytic frame curve. Its tangent can be parametrized so omega(0)=(alpha,beta,1): differentiating u dot E=0 and v dot H=0 gives omega_y=beta omega_z and omega_x=alpha omega_z at zero, and every nonzero tangent has omega_z != 0. Reparametrize analytically again with derivative 1 at zero and appropriate second derivative to make omega_z'(0)=0 (the nonzero z component permits this). The physical contact curve is unchanged. For example a quadratic reparametrization locally suffices. Differentiating the two contact equations twice, using u_i''=omega cross (omega cross u_i) + omega' cross u_i, gives

    omega'(0)=(-beta(alpha^2+1), alpha(beta^2+1), 0).

In coordinates this yields the following actual frame derivatives:

    u'=(0,1,-beta),  v'=(-1,0,alpha),  w'=(beta,-alpha,0),
    u''=-(beta^2+1)e1 + alpha beta u',
    v''=-(alpha^2+1)e2 - alpha beta v',
    w''=(alpha(beta^2+2), beta(alpha^2+2), -alpha^2-beta^2).    (4)

For clarity, the first second-contact differentiation reads beta(alpha beta+omega'_z)+alpha-omega'_y=0; the second reads alpha(alpha beta-omega'_z)+beta+omega'_x=0. Thus the formulas use the actual curved constraint family, not a tangent-line or constant-angular-velocity approximation. Define the normalized width derivatives at zero

    ell_1 = c-beta a, ell_2 = -c+alpha b, ell_3=beta a-alpha b.

By (1), their sum is zero, as necessary for local minimality on the curve. From (3) and (4), the exact second derivative of log volume is

    F''(0) = -2(alpha^2+beta^2+1)
             + 2 alpha beta c + 2 alpha a + 2 beta b
             - (ell_1^2+ell_2^2+ell_3^2).                         (5)

Indeed u'' dot p/L1 = -(beta^2+1)+alpha beta ell_1, v'' dot q/L2=-(alpha^2+1)-alpha beta ell_2, w'' dot r/L3=-(alpha^2+beta^2)+alpha(beta^2+2)a+beta(alpha^2+2)b; sum these and subtract the squares from logarithmic differentiation, cancelling the mixed cubic terms. The reciprocal stationarity in (1), not just stationarity along the chosen curve, is what controls this expression. From (2),

    F''(0) <= -2(alpha^2+beta^2+1)+2(|alpha beta|+|alpha|+|beta|)
            = - (|alpha|-|beta|)^2 - (|alpha|-1)^2 - (|beta|-1)^2
            <= 0.                                                  (6)

The first inequality also discards the nonpositive squared derivative sum in (5). If the result is strict, the smooth restriction to the actual curve immediately contradicts local minimality. We resolve all equality cases, rather than treating (6) as a strict inequality unconditionally.

## 4. Equality is a strict fourth-order descent, not a possible counterexample

Equality F''(0)=0 in (5)-(6) forces all three squares of (6) to vanish. Thus alpha,beta each equals +1 or -1. Equality in the three absolute-value bounds forces

    a=alpha, b=beta, c=alpha beta.

The positive width ratio bounds used in (2) force L1=L2=L3=L, because each reciprocal pair has product 1 and both dominate 1. The two-sided derivative values ell_i all vanish. The selected differences in their **actual exposed faces** are then

    p=L(1,alpha beta,alpha), q=alpha beta p, r=alpha p.

They need not be different vertex-pair choices, and no new contact is inferred solely from coordinate saturation. The useful implication is that along the actual curve preserving all contacts the three width squares have constant sum:

    L_1(t)^2+L_2(t)^2+L_3(t)^2
      = (p dot u(t))^2 + (p dot v(t))^2 + (p dot w(t))^2
      = ||p||^2 = 3L^2.

This follows from orthonormality; the signs of the three fixed support differences have no effect on squares. At zero all widths equal L. Formula (4) gives their individual second derivatives at zero as -2L,-2L,+4L respectively (the normalized first derivatives are all zero). Hence for every sufficiently small nonzero t the three positive widths are not all equal. By the arithmetic-geometric mean inequality on the three width squares, the product of the widths is then strictly less than L^3. There is real descent even in the vanishing-Hessian case, without any numerical perturbation or reliance on a formal Taylor term of undetermined sign. This completes the contradiction from Section 3: **no regular adjacent pair's analytic curve can retain all original contact equations in a neighborhood of a local minimum.**

## 5. A third contact isolates each local minimum, and an exact finite enumeration

There are finitely many original edge-face contacts. Fix a regular adjacent pair from Section 2. Their constraint set is a real analytic one-dimensional embedded curve locally. Restrict each remaining original orthogonality equation to this curve. If all are identically zero near the minimizing frame, every original exposed face retains its full vertices by Section 1, in contradiction with Sections 3-4. Therefore at least one third contact equation is a nonidentically-zero real analytic function of the curve parameter that vanishes at the minimizing frame. A nonzero real analytic function in one variable has isolated zeros in its domain, so this frame is an isolated local solution of the three selected orthogonality equations. It follows at once that there are at least three distinct contacts, with the two regular ones adjacent. The proof works also if more than three contacts exist and their tangent normals are linearly dependent; no transversality for the third equation is required.

The isolation can be made fully algebraic and gives a straightforward exact finite enumeration. For each prospective pair of adjacent contacts E,H, let u dot E=0, v dot H=0, and require the axes orthonormal. Near a regular solution, at least one of H cross u or E cross v is nonzero: if both vanish, E is parallel to v and H parallel to u, and the two infinitesimal constraints are dependent. Interchange the order of the pair if necessary (and choose the sign of the third axis to keep a right-handed frame), so H cross u != 0. Then all frames in this branch are obtained by taking u on the unit great circle perpendicular to E and either sign of

    v = (H cross u)/||H cross u||,
    w = u cross v.

For a third hull edge direction J, the equation for it to be orthogonal to the indicated axis becomes one of

    J dot u = 0,                             (third contact on first axis)
    J dot (H cross u) = 0,                   (on second axis)
    J dot H - (J dot u)(H dot u) = 0.        (on third axis)

The last identity uses u cross (H cross u)=H-(H dot u)u; signs and the nonzero normalizing factor are immaterial to zero sets. Each is the restriction of a linear or quadratic polynomial to the great circle. If identically zero on that circle it does not isolate a regular frame; otherwise it has at most four roots on the circle (e.g. parameterize by rational tangent half-angle in an orthonormal circle basis, obtaining an equation of degree at most four, with the omitted point included by the homogeneous parameter). A polynomial vanishing identically on a nonempty open circle arc is identically zero on the whole circle. In particular the third contact isolating a local minimum from the previous paragraph certifies a nonidentically-zero equation in one of these branches. Discard zero cross products and identically-zero equations in this enumeration, but process both orders of the prospective adjacent pair. The regular-pair proof ensures that none of the minimizing frames are lost. For each candidate evaluate the tight box of the entire polytope; one of them is a global minimum, which exists by continuity on compact SO(3). A candidate need not have those particular contacts as actual support edges, but evaluation always yields a valid enclosing box, so extra candidates cannot lower the returned value below the optimum. This avoids any need to filter tangencies or prove candidate local optimality separately.

There are O(E^3) edge triples and axis-role choices (fixed constant) and at most finitely many, uniformly bounded solutions for each nonidentical circle equation. For rational edge directions one may construct an orthonormal basis for the plane E-perpendicular by algebraic square roots starting with rational perpendicular vectors; the univariate degree-four parameter and the further square root normalizing v give uniformly bounded algebraic degrees in the input field. Standard exact real root isolation then handles the finite candidate set. This statement concerns the number of candidate orientations, **not** the work of querying every support direction or a new subcubic time bound. It establishes the exact structural premise for the earlier triple-edge approach, including a local isolation guarantee stronger than merely having three contacts. Numerical tolerances and implementation details remain separate.

## 6. Reproduction

`verify.py` uses only Python's standard-library exact integers and fractions. It separately checks the reciprocal-coordinate curvature identities, actual derivatives satisfying both contact equations and orthonormality, literal full-dimensional rational vertex banks with two nonparallel edge-face contacts and with many redundant contacts, exact lower volume at both signs of a nearby analytic curve parameter, tight support faces, all four equality cases with the opposite cube corners, the singular-axis cases, and the linear/quadratic third-contact polynomial on actual rational circle directions. Squared norm denominators are kept exactly; no approximate square roots are needed to compare physical volumes. The fixture is a finite falsification attempt and reproducibility guard, not a substitute for the quantified proof above.
