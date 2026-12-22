# F709. An extension and a wide example for F708

Private addendum; main F708 proof still pending independent audit. This addendum does not touch the main F701 or F706 proofs.

## Avoid excluding all positive characteristics

Under the F708 hypotheses, its higher congruence argument works over every algebraically closed field of characteristic chi **different from ell**, in addition to characteristic zero. Only the multisection descent in F708 §1 needs checking compared with the characteristic-zero proof. If Z is an integral support subvariety, E=K(Z), the finite-dimensional projective span of the geometric reduced rank-one fiber descends over the perfect closure E^perf. Indeed after replacing the fiber by its reduced subscheme over a perfect field it is geometrically reduced, and its span descends by the linear ideal. Over E^perf the same quadratic-degree bound then produces a finite point of degree m≤2^(c−1). All coefficients of a presentation by a primitive element and of the point in the projective coordinates use only a finite purely inseparable E'/E. Descend the degree-m point after choosing E' large enough; as the minimal polynomial over E^perf is contained in E'[x], it remains irreducible there, and the projective equations still hold by field injection. The total degree of the resulting extension of E is m·chi^j, an ell-adic unit since m<ell and chi≠ell. Thus the K-support lifting works exactly as before. GRR, projective Grassmannian Chow presentation, and properness of Quot all apply, with the same denominators invertible at ell. This does not claim characteristic ell itself.

The rational-ramp folding in F704 can now use any sufficiently good folding prime chi different from ell. If a desired divisibility condition is ell^e|width, then folding a P-cell gives width P·chi; necessary ell^e|P. In particular under F708's hypotheses a rational-ramp bulk with saturating q products per column cannot evade the higher prime-power phase by choosing a nonperiodic ramp over Q.

## A wide instance not already supplied by these preceding tests

For a=b=8, q=15 and δ=3432. Set t=3458=26·133. This is t≥δ, so the one-term ordinary border-substitution bound from F703 does not provide +1. It is an even width and satisfies the F706 necessary period 26, so neither the residue of F701 nor the second-Chern residue of F706 excludes 15t. But d=4, ell=11 in F708: 3458 is not a multiple of 11. Thus the new congruence gives
  Rbar(<8,8,3458>) >= 51,871.
This comparison is with the preceding tests (not an exhaustive literature claim for that individual format). In the family a=b=k with 2k−5 an odd prime ≥11, F706 plus this d=4 test requires t divisible by 2(2k−3)(2k−5), since the neighboring odd integers are coprime. For k=63 the d=4 prime-power test is 11², giving period 29,766 when combined with the characteristic-zero F706 condition.
