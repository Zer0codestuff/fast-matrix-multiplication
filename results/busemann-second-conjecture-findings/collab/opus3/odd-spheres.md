# Opus-3: odd spheres, a check, an improvement and an obstruction

2 January 2027. Internal draft, not externally reviewed. Continues `../coord-lead/odd-spheres.md` and uses its notation: a: S -> X with involution t, a(v) != a(tv), Phi(w,v) = d(w,a(v)) - d(w,a(tv)), V = {alpha < |w| < alpha + 3A}, H_w = {v: Phi(w,v) <= 0}, Z_w = {v: Phi(w,v) = 0}, N, W = {F = 0}, A_- = {F < 0}, vertex o.

**The existence of an odd sphere is not proved. The second Busemann conjecture is still open.**

- Theorem Q: I found no error.
- Theorem Q' below: condition 2 (H_w acyclic) can be weakened to **H_w connected, for one w**.
- Proposition 3: walls cannot be thin. In Construction 3.2 a thin separating band violates condition 1 already in Euclidean space, unless alpha is large compared with e. So the free choice of Sigma does not avoid bad directions at a bounded ratio alpha/e.
- Section 4 states what blocks existence. I have no configuration that defeats all odd spheres.

## 1. Check of Theorem Q

The two new points hold.

*One w is enough.* By condition 1, with strictness at all nearby levels, the sets {Phi <= 0} and {Phi >= 0} are universally locally acyclic over V. The projection V x S -> V is proper and V is connected. So the cohomology of H_w does not depend on w.

*The value.* The motion of w to a(v) keeps F < 0 and ends on D. On D we have |a(v)| <= alpha, so D does not meet V x {o}, and neither does TD. The chain e exists because H_k(N) = 0. The cycle lam e - C' - (chain in the closure of A_-) has intersection number 0 with the proper cycle TD, and C'.TD = ±1. So lam != 0. No degree of a is used.

## 2. Connected instead of acyclic

**Theorem Q'.** Theorem Q holds with condition 2 replaced by: H_w is connected for one w in V.

*Proof.* Work over Q. Nothing is lost: L_*(Z) -> L_*(Q) is an isomorphism after inverting 2, because the Witt groups of finite fields are 2-primary torsion.

*Connectivity.* By condition 1, {Phi(w,.) < 0} -> H_w is a cohomology equivalence. So H_w, tH_w and S - H_w = t{Phi(w,.) < 0} are connected. Alexander duality in S gives H^(k-1)(H_w) = 0. Mayer-Vietoris in S gives H~^i(Z_w) = H~^i(H_w) + H~^i(tH_w) for i < k-1. So Z_w is connected. It is a closed homology (k-1)-manifold, since Z -> V is smooth and Z is a homology manifold.

*The sheaf.* W is a homology (2k+1)-manifold off V x {o}, by the motion of w. Near V x {o} it is the fibrewise cone on Z -> V. Let j be the inclusion of W° = W - V x {o} and

    P = tau_{<= k/2 - 1} Rj_* Q    near V x {o},   P = Q elsewhere.

The links Z_w have odd dimension k-1. Their cohomology in degrees <= k/2 - 1 is dual to that in degrees >= k/2, and there is no middle degree. So P is self-dual (middle perversity), and T^* preserves P and its form. The cohomology sheaves of Z -> V are locally constant, by condition 1. So P is universally locally acyclic over V near V x {o}, and its relative dual is P[k].

*Divisibility.* The proof of Theorem R uses the family over V only through the functor F -> p^*F, its compatibility with duality, and freeness of T off the section. Replace p^*F by p^*F ⊗ P. It is again exact in F and commutes with duality, because P is locally acyclic and relatively self-dual. Off the vertex nothing changes, so the free part is null-homotopic as before. Hence the class s of P with the form x ∪ T^*y satisfies s = I(X) b with b in Z[1/2].

*The value.* We show that the cohomology in degree k is the same as if H_w were acyclic. V is homotopy equivalent to S^k, and it is simply connected, so H^k(V;-) and H^(k-1)(V;-) only see columns 0 and k.

- The cone of Q_W -> P lives on V x {o}, with cohomology H^i(Z_w), 1 <= i <= k/2 - 1. It contributes to total degrees k-1 and k only through i = k-1, k in column 0 or i = -1, 0 in column k. None occurs. So H^k(W_J) = H^k(W_J;P) for each interval J.
- Let Abar be the closure of A_-. The cone of Q_Abar -> Rj_*Q_(A_-) has cohomology H~^i(H_w). In total degrees k-1 and k it contributes H^(k-1)(H_w) = 0, H^k(H_w) = 0 and H~^0(H_w) = 0. So H^k(Abar_J) = H^k((A_-)_J).
- V x {o} has codimension k in W. So W has a fundamental class in Borel-Moore homology, and the form on H^k(W_J;P) is < x ∪ T^*y ∪ h^*delta, [W] >.

So the computation of Theorem Q applies word for word in ordinary cohomology. H^k(W_J) = H^k(Abar_J) + H^k(T Abar_J), since H^k(N_J) = H^(k+1)(N_J) = 0. After restriction from a larger interval each summand has rank one. Classes that extend to Abar are isotropic, and lam != 0 by the chains e, C', D, TD, which stay away from V x {o} or are mapped to ordinary homology. By F7 of Opus-1's audit, applied to the self-dual object P, s = ±2. So I(X) divides 2 in Z[1/2], and I(X) = 1. QED

Remark. If H_w is not connected, s can change. Section 3 shows S - Z_w with four components for a pairing in R^3, where the formula s = ±2 is not available.

**Use.** Condition 2 is now a condition on components for a single w. Higher cohomology of H_w, which three-ball phenomena can create, no longer matters.

## 3. Walls have a minimal width

**Lemma 2 (envelope).** Let X be R^(k+1) and a(v), a(tv) a smooth odd sphere. Put n(v) = a(v) - a(tv) and h(v) = (|a(v)|^2 - |a(tv)|^2)/2. Then Phi(w,.) has a critical zero at v if and only if

    <w,n(v)> = h(v)   and   <w,dn(v)> = dh(v).

So the bad w are the points of the **envelope of the bisectors** of the pairs. If n(v)/|n(v)| is a local diffeomorphism to the unit sphere, and h is rescaled accordingly as a function h(n) of the unit normal, then each v gives exactly one bad point

    w = h n + grad h,   |w|^2 = h^2 + |grad h|^2.                       (1)

*Proof.* Phi has the sign of |w-a(v)|^2 - |w-a(tv)|^2 = -2<w,n> + 2h, and the same critical zeros. For unit normals, <w,n> = h and <w,xi> = dh(xi) for xi tangent at n. QED

**Proposition 3.** In Construction 3.2 for X = R^(k+1) write v as a unit vector, a(v) = q(v)v and a(-v) = (q(v)-e)v, with q of class C^1. Then h = q - e/2, and the bad point of v is

    w = (q(v) - e/2) v + grad q(v).

Condition 1 holds for all w with alpha < |w| < alpha + 3e only if |grad q| <= alpha everywhere. So the band 0 < q < e, measured along any curve across it, has angular width at least **e/alpha**.

*Proof.* (1) gives the formula. If Sigma is nonempty there are points with q = 0 and with q = e, and S is connected. There grad q = 0 and |w| = e/2 <= alpha, as alpha >= A = e. The function |w(v)| is continuous on the connected set S. If it never lies in the open interval (alpha, alpha+3e), it stays <= alpha. So |grad q| <= alpha. Integrate along the curve, where q changes by e. QED

Here "bad" means a critical zero. It is a genuine failure and not only a degenerate critical point for the equatorial wall: `check_wall.py` takes e = 1 and k = 2. With angular half-width 0.05, the set Phi != 0 has four components for w near the axis with |w| = 1.5. At |w| = 3.5 it has four at latitude 90 and two at latitude 80, so Z_w changes with w. With half-width 1.2 there are two components in all samples. This is a grid count in dimension 3, used only as an illustration.

**Consequences.**

1. The remark after Construction 3.2, that condition 1 has to be checked only over the band, is right. But the band cannot be chosen arbitrarily thin with alpha/e fixed. The obstruction is at the junction between the band and the cells of Lemma 3.1, where the motion along g_v and the motion along S(c,e) cancel.
2. Thin bands need alpha/e -> infinity. Then d(w,.) is almost flat on B(c,e) in the directions across, and the strict gain in Lemma 3.1 is of relative order e/alpha. In a coarse version the admissible error is then of this order too.
3. By (1) the real freedom is the function h. In each direction n the bisector can be displaced by h(n), where h is odd in the sense h(-n) = -h(n) and |grad h| is at most about alpha. A bad tube of width delta around one line can be passed by a displacement of order delta over an angle of order delta/alpha. So isolated small widgets are harmless. Bad sets that are present at all positions and scales are not.

## 4. Existence: what blocks it

Not proved. These are the attempts and the point where each one stops.

- **Cells sigma^p x tau^q.** In the middle cells a zero (x,y) is bad for w if x is critical for d(w,.) on sigma and y is critical on tau. For a cell in a metric sphere the critical w form one line (Lemma 3.1). For a cell in an intersection of two metric spheres the corresponding statement is a level-changing motion for three distance functions, and this fails in general (Theorem 6 in `../opus2/distance-charts.md`). Coord-Lead's index argument shows that cells of codimension about k/2 cannot be avoided. So cells of Lemma 3.1 type do not suffice, whatever the centres.
- **Stabilising by R^j.** In X x R^j take a function G = D_x(xi) + (H(xi) - s).q with H an even map of the directions xi to R^j. This moves the bad points to s = H(xi), but for the same x. No bad point disappears.
- **Energy (Theorem 12 of Opus-2).** It makes finitely many fixed functions d(.,z_i) almost affine at most scales. Condition 1 concerns all w in the shell, and w may depend on the centre and the scale. Averaging over the z_i gives the v-motion but loses the w-motion, as in section 5 of `one-scale.md`.
- **Making the v-motion free.** Let g: V -> R^(k+1) - 0 and F_v(w) = C_w(-v) - C_w(v), C_w(v) = max_p (<g(p),v> - d(w,p)). C_w is convex in v, and moving v in the direction g(w) lowers F_v(w) whenever the maximising p are close to w. So the v-side is then automatic in every metric space. The w-side becomes regularity of the functions <g,v>, which is the distance chart problem. Each side can be had for free, but not both by this method.

**What a counterexample would need.** By Theorem Q' every odd sphere in it violates condition 1 or has H_w disconnected for all w. In the language of Lemma 2, for every odd family of pairs the envelope of the bisectors enters every shell, or the components are wrong. I have not derived a concrete configuration from this, and I do not claim one.

**What I would try next.** Condition 1 is needed only to make the localised object over V a pullback. A bad set B in V could be allowed if its contribution to the relevant L-homology of V vanishes. That contribution lies in the image of H^lf_1(B;Q) -> H^lf_1(V;Q), so it vanishes when no closed part of B runs from the inner to the outer end of V. The divisibility then survives on a separating open set. What is missing is the value s on a cut adapted to B, since the contraction of A_- uses a thick shell. This is an idea, not a result.

## 5. Status

| statement | status |
|---|---|
| Theorem Q | checked, no error found |
| Theorem Q', connected instead of acyclic | proved in draft, modulo Theorem R; needs a second reader |
| Lemma 2, Proposition 3 | proved |
| Existence of an odd sphere in every G-space | **open** |
| A configuration defeating all odd spheres | not found |
| Second Busemann conjecture | **open** |

For a second reader: the replacement of p^*F by p^*F ⊗ P in Theorem R, and F7 for P.
