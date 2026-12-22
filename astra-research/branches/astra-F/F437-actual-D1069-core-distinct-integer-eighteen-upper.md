# Integer 18 upper for the original D1069 core, with local uniqueness obstructions to 17

This is the original rational-base D1069 core (R) at (-1,-1,-1), not the separate exceptional D961 integer tensor. Its 4,096 full coordinates are integral. The F436 rational 17-slot 2-local decomposition has 14 whole atoms integral over Z and exactly three whole atoms of denominator 15. Their sum is integral and has an explicit exact four-product integer replacement, giving
[
  17le operatorname{R}_{mathbb Z}(R)le18,
  qquad operatorname{R}_{mathbb Z_2}(R)=17,
  qquad operatorname{R}_{mathbb Q_2}(R)le16.
]
The lower is the actual F424/F428 binary reduction; the 2-adic upper has odd denominators, and the original rational tape gives the Q₂ upper. No global M4 integer record or exact Z rank17 is asserted.

## Four-product repair

The three fractional atoms are indices 0,3,12 of the F436 gauge63 rational 17-tape (zero-based). Their marginal dimensions are (3,2,3). Taking saturated integer Tucker coordinates on these marginals gives a small pencil, in literal order A, B-short, C. Its two 3×3 slices are
[
 egin{pmatrix}0&-2&-3\2&4&3\5&-38&-42end{pmatrix},
 qquad
 egin{pmatrix}0&5&7\-5&-10&-7\-12&88&98end{pmatrix}.
]
It has the explicit four-product integer tape with row labels (A factor, B factor, C factor):
```
( 1,-1,0)  ( 2,-7)  (-4,26,30)
(-1, 2,0)  (-2, 5)  (-1,-1, 0)
(-1, 1,1)  (-1, 2)  (-3,26,28)
(13,-13,2) ( 1,-3)  ( 1,-6,-7)
```
Lifting through the certified integer support matrices and adding the 14 integral terms verifies every full ambient coefficient. The verifier expands both the three-term rational source packet and four-term integral packet on the complete native format, so it does not rely on uniqueness of the chosen Tucker chart to prove the upper.

No three integer products could replace precisely this three-slot packet: its long coefficient columns are bases of their marginal spaces, and the three short rays are pairwise nonproportional. Over Q choose a generic invertible slice. Dividing a second independent slice by the invertible one yields an operator with three distinct eigenvalues, so each eigenline and each dual projection is fixed; this forces the same three rational whole atoms in any rank-three decomposition, up to ordering. They are nonintegral. Thus the fixed-packet integer repair is sharp at four, though a different larger repair could still give total17.

## One additional helper is insufficient

For each of the 14 possible helpers retained from the integral slots, consider the three fractional atoms plus the helper. In all 14 cases a factor mode has marginal dimension four. In its opposite two-factor span, the only rational rank-one lines are the four displayed dyads. The elementary certificate tests every subset of at least two active dyads: for a sum over s nonzero coefficients, the matrix rank is at least the two column-space ranks minus s (Sylvester). This is at least two for every subset in each of the 14 packets. Thus a rank-four decomposition must use all four original lines in the opposite pair span. Their coefficients are uniquely fixed by the target, so the three fractional atoms cannot be repaired with a single integral helper. Out of the 91 choices of two helpers, the same test closes 88 (not the three pairs drawn from slots {1,7,9}); no conclusion is claimed for arbitrary full-space recomposition.

Replay: `python3 f437-replay/verify_F437_D1069_integer18.py` (full integer upper) and the bounded local census `python3 f437-replay/scout_F437_fixed_helper_repair_obstructions.py`. The output integer18 JSON has SHA 73550df2037d202a8e023ee88c56d34c24450a56779593e6465fe790619c8177. The public DPS variant is [arXiv:2603.18699v3](https://arxiv.org/abs/2603.18699v3); the fixed native D1069 and F436/F437 tensors and their field distinctions are the local inputs.
