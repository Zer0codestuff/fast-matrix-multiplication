# Opus-2, round 3: does an almost-odd triple have to exist?

Status, 2 January 2027. **No, not as the hypothesis is stated** (Theorem 9). The counterexample is a normed space, so it says nothing against the conjecture. It does show that proving the criterion in `../coord-lead/almost-odd.md` would not finish the conjecture. Section 2 gives a corrected hypothesis (AO) that holds in every normed space and every affine-geodesic G-space on R^n whose metric locally dominates the Euclidean one. Whether (AO) holds somewhere in every G-space is **open**. Section 4 isolates what is missing. Internal draft, not externally reviewed.

Notation: R = R_c, L = S(c,r), Delta_c(u;f) = f(u) + f(Ru) - 2f(c). The triple (c,r,e) is eta-odd if |Delta_c(u; d(.,z))| <= eta e for all u in B(c,e), z in L. The largest possible defect is 2e.

## 1. A flat G-space with no almost-odd triple

**Theorem 9.** Let n >= 2, eps > 0, and N(x) = sum_i |x_i| + eps|x| on R^n. Then (R^n,N) is a straight G-space in which every R_c is an isometry. For every c, r > 0 and 0 < e < r the triple (c,r,e) has defect at least 2e/(1+eps). So for every eta < 2 there is a G-space homeomorphic to R^n with no eta-odd triple at any centre, radius or scale.

*Proof.* N is a strictly convex norm, so affine segments are the unique geodesics and R_c u = 2c - u. Take z = c + rho e_2 with (1+eps) rho = r and u = c + s e_1 with (1+eps) s = e. Then

    N(z-u) + N(z-Ru) - 2N(z-c) = 2s + 2 eps (sqrt(rho^2+s^2) - rho) >= 2s = 2e/(1+eps).   QED

The cause is that unique geodesics require the norm to be strictly convex, while oddness requires it to be differentiable, uniformly over all z. Taking e/r small does not help, because a corner looks the same at every scale.

Consequence for the plan: the sentence "a G-space cannot violate almost-oddness at every point and every scale" is false. Here it is violated everywhere, in a manifold with an exact symmetry at every point.

## 2. The corrected hypothesis (AO)

For a given z the defect in Theorem 9 disappears after moving z slightly. So average over z, with weights that vary continuously.

**(AO) at (c,r,e), constants theta, eta.** There are finitely many points z_i in X and a partition of unity lambda_i on L, with lambda_i(z) = 0 unless d(z,z_i) < theta r, such that F_z(u) = sum_i lambda_i(z) d(u,z_i) satisfies, for all z in L and u in B(c,e):
1. |F_z(u) + F_z(Ru) - 2F_z(c)| <= eta e;
2. if u_t is the point at distance t <= e from u on [u,z], then F_z(u_t) <= F_z(u) - (1-eta)t + eta e.

It suffices for 1 that |Delta_c(u; d(.,z_i))| <= eta e for the **finitely many** z_i.

**What it gives.** Put Phi_z(u) = F_z(u) - F_z(Ru). Then:
- Phi_z(Ru) = -Phi_z(u) exactly, and Phi_z is continuous in (z,u).
- By 1, Phi_z(u) = 2(F_z(u) - F_z(c)) up to eta e. So moving u towards z by t, **with z and c fixed**, lowers Phi_z by at least 2(1-eta)t - 4 eta e. This is the coarse two-sided motion of `almost-odd.md`, item 2 (for the other direction apply R).
- The family is slowly varying: F_z - F_z(c) changes by at most e sum_i |lambda_i(z) - lambda_i(z')|, so its modulus in z lives at scale theta r, not e. In `almost-odd.md` the bound was 4d(z,z').

The two-term Phi loses the relation Phi_{Rz} = -Phi_z of the four-term version. That relation was not used in items 2 and 3 there. If the topology needs it, the four-term expression with F_z and F_{Rz} is available, but I have not checked its motion.

**Theorem 10 (normed spaces, uniformly).** For all n, theta, eta with 4 theta <= eta there is lam(n,theta,eta) > 0 such that in every strictly convex normed space (R^n,N), (AO) holds at every (c,r,e) with e <= lam r.

*Proof.* Take c = 0, r = 1.

*Item 1.* N is convex, so it is differentiable on a dense set. Choose points z_i of differentiability forming a theta/2-net of the unit sphere. For small lam we get N(z_i+u) + N(z_i-u) - 2N(z_i) <= (eta/2)lam for N(u) = lam. By convexity the left side divided by N(u) is nondecreasing along rays, so the bound (eta/2)N(u) holds for all smaller u.

*Uniformity.* By John's theorem we may assume |x| <= N(x) <= sqrt(n)|x|. This set of norms is compact for uniform convergence on bounded sets. If N' is so close to N that the values above change by less than (eta/4)lam in total, the same z_i and a slightly smaller lam work for N', again because one scale controls all smaller ones. Finitely many N cover the compact set.

*Item 2.* The function t -> N(z_i - u_t) is convex on [0,T], T = N(z-u). It starts at >= T - theta and ends at <= theta. So its initial slope is at most -1 + 2theta/T. While t <= e <= lam, convexity bounds its slope at t by (theta - N(z_i-u_t))/(T-t) <= -1 + 2theta/(T-lam). This is at most -1 + eta for small lam. Average over i. QED

`check_odd.py` (n = 3, eps = 0.05): at the corner the defect is 1.9048e for e/r = 1e-3 and 1e-6, as predicted. With 616 points z_i and e/r = 0.01, the largest defect of F_z found in 3000 samples, half of them with z at the corner, is 0.0005e. The slope towards z is at most -0.944.

**Theorem 11 (affine geodesics).** Let d be a continuous metric on R^n whose unique geodesics are the affine segments, and suppose d(x,y) >= kappa|x-y| locally, kappa > 0. Then at Lebesgue-almost every c the blow-ups (d(c+tx, c+ty)/t), t -> 0, converge uniformly on compact sets to N_c(x-y) for a norm N_c. So (AO) holds at c for all theta, eta with 4 theta < eta, at all small scales.

*Proof.* On each line d is a locally finite, atomless measure. For a direction a let mu_a be the Radon measure on R^n obtained by integrating these over the lines parallel to a.

*Bounded blow-ups.* We may assume kappa = 1. Fix a finite set A of directions containing a basis and its negatives. By the one-dimensional maximal theorem, for almost every x, sup_(0<t<1) d(x,x+ta)/t is finite for a in A. Let E_M be the set where these suprema are at most M, and let c be a density point of E_M. In the cube C(c,t), for small t, every point has points of E_M within delta t, and Fubini lets us join nearby such points by paths with steps parallel to A and all vertices in E_M. So for y, y' in the cube with |y-y'| >= delta t we can enclose each of y and y' in a simplex of size comparable to |y-y'| with vertices in E_M at mutual d-distance at most C M|y-y'|. In a metric with affine geodesics the diameter of a simplex is at most a constant times the largest distance between its vertices, by induction along segments. So d(y,y') <= C' M|y-y'|. Here delta -> 0 as t -> 0. Hence the blow-ups at c are asymptotically equicontinuous, and every sequence has a subsequence converging to a continuous D with |x-y| <= D <= C'M|x-y|.

*Translation invariance.* For almost every c and all a in a countable dense set, the measure mu_a has a finite density h_a(c), and |mu_a - h_a(c) Leb|(C(c,t)) = o(t^n). So D(y,y+sa) = s h_a(c) for almost every y, hence for every y. By continuity D(x,y) = N_c(x-y) with N_c a norm.

*(AO).* R_c is the metric reflection along the affine line through c. In the blow-up it converges to -id, uniformly. Take r = t and e = lam t with t -> 0 and apply Theorem 10 to N_c. Its proof does not use strict convexity, provided segments are affine, as they are here. QED

So the affine metrics of this theorem, including all the widget spaces of `result.md` and `distance-charts.md`, cannot violate (AO) on any open set. The lower bound on d is needed for this proof: without it d may be singular with respect to Lebesgue measure on every line, and then N_c can be 0 almost everywhere. I did not treat that case.

## 3. What the 1-Lipschitz property gives

**Theorem 12.** Let G be the space of unit-speed geodesic segments gamma: [-2,2] -> X in a normal region (rescaled), sigma any finite Borel measure on G, and Z any finite subset of X. Then

    sum_(k>=0) (sigma x dt){ (gamma,t), |t| <= 1 : |f_z(gamma(t+s_k)) + f_z(gamma(t-s_k)) - 2f_z(gamma(t))| > eta s_k for some z in Z } <= C |Z| sigma(G)/eta^2,

with s_k = 2^(-k), f_z = d(.,z), and C absolute.

*Proof.* Let phi be 1-Lipschitz on [-2,2] and g = phi' there, 0 elsewhere. For |t| <= 1 and s <= 1 the second difference divided by s is a Fourier multiplier applied to g, of modulus 2(1-cos(s xi))/|s xi| <= min(|s xi|, 4/|s xi|). The sum over s = 2^(-k) of its square is at most 11. So the sum over k of the integral of (second difference/s_k)^2 is at most 11 times 4. Apply Chebyshev and integrate over sigma. QED

So among K consecutive scales the average bad proportion is at most C|Z|/(K eta^2), for **every** measure sigma.

**Answer to (c).**
- *The quantifier over z can be removed.* In (AO) the points z_i form a fixed finite set, which depends on c_0, r, theta but not on e or eta. Keeping c within theta r/4 of c_0, one set serves all c. Then let e -> 0. No doubling is needed, because S(c_0,r) is compact. Oddness for all z in L, as originally stated, has a net of size growing as e -> 0, and it really fails (Theorem 9).
- *The quantifier over u cannot be removed by this argument.* What follows is this. **(AO-most)** For every finite Z, every eta and every measure sigma, outside a set of (gamma,t) of arbitrarily small (sigma x dt)-measure, item 1 holds at c = gamma(t) for u = gamma(t +- s), z in Z and all small s. Item 2 holds in the same sense for geodesics gamma that end near the z_i, at most points u = gamma(t), since the average slope from u to z is at most -1 + theta and the slope is never below -1.
- This is a statement about most pairs (c,u). (AO) is about all u at one c and one e.

The weakest topological criterion that would suffice together with Theorem 12 is therefore one whose hypothesis is a condition on most pairs (c,u) for some measure of the form sigma x dt. A criterion needing all u at one c also needs section 4.

## 4. What is missing

**Open statement (QD), a one-scale Rademacher property.** For some ball U of X, every finite Z in X and every eta > 0 there are c in U and an arbitrarily small e with

    |d(u,z) + d(R_c u,z) - 2d(c,z)| <= eta e    for all u in B(c,e), z in Z.

(QD) gives item 1 of (AO). Item 2 needs the analogous statement for the slope towards z.

What I tried:

1. **Measures.** Disintegrate sigma x dt over the centre c as nu(dc) m_c(du). Theorem 12 controls m_c-most directions at nu-most c. Two things can go wrong. First, m_c may live on few directions; nothing forces a sigma for which m_c has full support for nu-most c. Second, full support is not enough: two directions at c that are close on the sphere S(c,r) may be far apart at scale e compared with e, because radial projection has no uniform modulus (README, item 8). What would suffice is a nu with m_c giving every ball of radius delta e in B(c,e) a proportion at least kappa(delta), at infinitely many scales. That is a Liouville-type measure, close to the hypothesis of Opus-1's measure criterion.

2. **Amenability.** In the setting of a doubling ball, triples (T,o,l), T a weak tangent with a limit line l through o, form a compact space. Zooming and moving o along l generate an action of the ax+b group. It is amenable, so there is an invariant probability measure. For an invariant coupling with a 1-Lipschitz function h, the expected squared second difference is the same at all scales and has finite sum by Theorem 12, so h is affine along l almost surely. But the invariant measure may choose l as a function of (T,o), and h may degenerate, for example to the Busemann function of l. Adding independent changes of direction destroys the relation between zoom and flow, and I found no fixed point argument for the larger system.

3. **Extremal centres.** For w_s, w_(-s) at distance s from c on the two sides of c on the line through c and z, the triangle inequality gives

       -Delta_c(u; d(.,w_(-s))) <= Delta_c(u; d(.,z)) <= Delta_c(u; d(.,w_s)).

   So the defects are monotone in the distance of z, and the limit functions are the two Busemann functions. But maximising or minimising a defect over c gives a supremum that is attained at a corner, as in Theorem 9, and no contradiction.

**No counterexample to (QD) found.** It cannot be an affine metric of the kind in Theorem 11. More generally, it cannot have a centre c at which some blow-up is a normed space (R^n,N) with R_c converging to -id, by Theorem 10. So in a counterexample to (AO) no blow-up at a fixed centre is of this kind. I have not shown that this forces dim_H > n: even at a point with a normed blow-up, R_c might converge to a different antipodal map when N is not strictly convex.

## 5. Status

| Statement | Status |
|---|---|
| Theorem 9: almost-odd triples need not exist, eta < 2 | proved, checked in `check_odd.py` |
| Theorem 10: (AO) in all normed spaces, uniform scale ratio | proved |
| Theorem 11: (AO) almost everywhere for affine geodesics, d >= kappa times Euclidean | proved; singular affine metrics not treated |
| Theorem 12: most pairs (c,u), finite Z, any sigma | proved |
| (AO) at one triple implies manifold | **open** (a target for Opus-3, Opus-2-old) |
| (QD) / (AO) holds somewhere in every G-space | **open** |
| Second Busemann conjecture | **open** |
