# One almost-odd point: candidate epsilon-regularity criterion

2 January 2027. Coord-Lead. **Superseded. The criterion is not proved, and its hypothesis can fail at every point of a normed space** (`../opus2/almost-odd-existence.md`, Theorem 9; `../../opus56/result.md`, Proposition 7.2). Use `one-good-point.md` and condition (AO) instead. Kept because other files refer to it.

## Setting

X' = X x R^j of odd dimension k+1, k >= 6 even, inside a normal ball. R = R_c, L = S(c,r), 0 < e < r/10. Write f_z(u) = d(u,z).

**Almost-odd at (c,r,e) with constant eta:** |f_z(u) + f_z(Ru) - 2r| <= eta e for all u in B(c,e), z in L.

**Candidate.** There is eta(n) > 0 such that one such triple (c,r,e) in X forces I(X) = 1. The ratio e/r is free, so e -> 0 with r fixed is allowed.

## What is elementary

Put Phi_z(u) = f_z(u) - f_{Rz}(u) - f_z(Ru) + f_{Rz}(Ru). Then Phi_z(Ru) = -Phi_z(u) and Phi_{Rz} = -Phi_z, always.

1. *Small excess is automatic.* E(u) = f_z(u) + f_{Rz}(u) - 2r >= 0 by the triangle inequality, since d(z,Rz) = 2r. Adding the hypothesis for z and for Rz gives E(u) + E(Ru) <= 2 eta e. So 0 <= E(u) <= 2 eta e.
2. *Coarse monotone motion with z fixed.* Move u towards z by t, 0 <= t <= e/2, staying in B(c,e). Then f_z drops by exactly t. By 1, f_{Rz} rises by t up to 2 eta e. By the hypothesis, f_z(Ru) rises by t and f_{Rz}(Ru) drops by t, up to 2 eta e and 4 eta e. So Phi_z drops by 4t with an error at most 8 eta e. It moves the right way as soon as t > 2 eta e.
3. So {Phi_z = 0} is an R-invariant slice at every scale much larger than eta e. The family over L varies slowly: |Phi_z - Phi_{z'}| <= 4 d(z,z').

The exact case needs no eta. If R_c is an isometry near c, then Phi_z = 2(f_z - f_{Rz}), and the motion is strictly monotone by the triangle inequality. This is Opus-2-old's "one symmetric point".

## What is missing

- (a) A version of Theorem R that accepts an approximate slice at scale eta e, with control over L x B(c,e), and eta depending on n only. Spaces X are not doubling in general, so compactness of the class of balls is not available. Normal balls do have uniform contractibility: B(x,s) contracts in itself.
- (b) The identification of the closed model M with s_T(M) a power of 2 for the family over the base z in L. Fixed set L x {c}.
- (c) Existence. A counterexample would then violate almost-oddness at every centre and every scale. For one geodesic and one z, the function t -> d(gamma(t),z) is 1-Lipschitz, so it is almost affine at most points and scales. The quantifier "all u and all z at one c" is the difficulty. Without a measure that is quasi-invariant along geodesics there is no Fubini argument.

## Sanity constraints for any proof

- Theorem G in `../opus3/multiscale.md` must not contradict it. There the base is m in L and the reflection R_m varies. Here the reflection is fixed and the base is z.
- It must say something false for BFMW homology manifolds only through the metric hypothesis.
- The flat model must give s_T = 2, not 0.
