# Exact division-free matrix multiplication with two compensating units

A fixed quadratic coefficient order gives an exact ordinary matrix multiplication algorithm using O(n^e) arithmetic operations over Z and, more generally, over every unital ring, with

`2.75852876 < e < 2.75852878`.

The size-34 kernel uses 16,895 ordered split products **over the quadratic order**, not 16,895 products over Z. The arithmetic bound over the original ring follows by simulating the quadratic order once throughout the recursion. It improves the previous checked signed-LITA direct-recursion bound in this repository, whose exponent is greater than 2.75971842904. No new unrestricted matrix multiplication exponent, small-square integer rank record, implementation speed or worldwide priority is claimed.

## 1. Two exceptional macro weights

For a macro chart with d labels, use the coefficient order

`O_d = Z[u]/(u^2 - (4-d)u + 1)`.

Assign d−2 labels weight 1 and two labels weights u and v=4−d−u. Both are units: uv=1. The sum of the d weights is 2. In the signed one-sided LITA aggregation, the cube on oriented edge (i,j) has coefficient xy(S−x−y), where x=w_i, y=w_j and S=sum w_i. Among the d−2 unit-weight labels of weight 1, every such cube disappears. Unlike the signed ±1 approach, only O(d) edge cubes survive, out of O(d²) candidates. The total stays 2 for even and odd d alike.

Here are the changes needed to extend the existing one-sided identity; simply substituting the weights into the signed script does not work. In the original one-sided chart, let σ_i be the half sign, W the repeated weight vector and g the removed position. Replace extraction rows by

`P_i = (σ_i/W_i)e_i* − (σ_i/W_g)e_g*.`

These pair with the retained embedding columns over O_d and satisfy the same weighted kernel constraints by cancellation. The zero-trace pivot can still be chosen as a unit (indeed ±1); the rank-one changes of section use the same zero products. In the pair table of the prior signed proof, replace the coefficients of z_i and z_j in its second and fourth products by x/y and −y/x respectively. After multiplication by their y or x factors, the linear z-correction in the old formal proof is unchanged. The added cross terms with u_i have coefficient x²/y before the common xy; afterward the coefficient is x³. Thus the two vertex corrections use unweighted sums of their off-diagonal forms and weights ±w_i³. With these replacements the same expanded triangle and oriented-pair identities apply. Identity of split coefficients is sufficient even when the target ring is noncommutative.

The odd chart is cut from 2d−1 down to 2d−2 using the earlier fixed defect restriction and its ordered trace repair. Here the defect row is the weighted hyperplane, with formula r_j=−w_j/w_g for its deleted coordinate, so this cut also uses only unit inverses. The counts below exclude any optional simultaneous-shift gauge. Only this confirmed formula is used in the tapes. All coefficient witnesses (28,30,32,34,36,38,40,44) are saved as two-coordinate streams; the independent C++ verifier checks every Brent coefficient without matrix sampling or symmetry hypotheses.

| side | order products |
|---:|---:|
| 28 | 9,937 |
| 30 | 11,987 |
| 32 | 14,301 |
| 34 | 16,895 |
| 36 | 19,785 |
| 38 | 22,987 |
| 40 | 26,517 |
| 44 | 34,625 |

## 2. Direct recursive scheduling at 34

The size-34 source uses u²+14u+1=0. The coefficient tape separates 15,008 singletons, width-2 packet counts 357/289/248 on the shortest/middle/longest ideal dimensions, respectively, and one width-33 packet in each direction. Every packet is a disjoint list of literal source labels. All terms grouped in a given mode have the same normalized factor. Verification checks the factor scalars exactly: the normalization divides only by an explicitly inverted unit if possible, otherwise by a common rational integer content that divides every coordinate. As a result each packet is an exact image of an ordinary one-axis matrix multiplication.

For t=e/3, the pressure root solves

`34^(3t) = 15008 + 894·2^t + 3·33^t.`

The established direct aspect-drift proof in `../ultra-five-square-lifting/integral-lita/SIGNED-LITA-DIRECT-DRIFT.md` is coefficient-ring independent: exact encoders and decoders are linear, and all products remain in split A-then-B order. Apply its one-tail Lyapunov condition at tilt 1e−8 and shape exponent 161/1000. The upper endpoints of the three exact forward-drift intervals satisfy the required strict inequality with slack greater than 0.000122. The finite tail threshold makes all rounded block dimensions comparable to the ideal dimensions; the Lyapunov proof covers additions, encodings, decodings and terminal naive calls, not just leaf counts. Independently checked alternative profiles at sides 30, 32 and 36 also improve the previous signed rate. Common-factor grouping and pressure are due to Kauers–Moosbauer–Wood, arXiv:2602.11041; the earlier signed direct drift proof is reused. The new ingredient here is the unit-compensated kernel.

## 3. Integer descent without a per-level cost

For any unital ring R adjoin a **central** generator u satisfying the monic quadratic relation. Each element is a pair from R. Integer linear operations act on the two coordinates separately. To multiply a+bu by c+du, use the three ordered products p=ac, q=bd, r=(a+b)(c+d), then return

`(p−q) + (r−p−q+(4−d_macro)q)u.`

All constants are fixed integer pairs. In particular multiplication by an encoder constant is a fixed R-linear map, not a variable-by-variable multiplication. Start with coordinates (input,0); the true output has second coordinate zero, so return the first. Whether or not the order remains a field extension after changing the base ring is irrelevant. This simulation incurs constant overhead on the entire operation schedule, **not** per recursion level. No inverses in R, interpolation or divisions are needed.

## 4. Replay and comparison scope

From this directory:

```sh
c++ -O3 -std=c++20 cyclic_qorder_verify.cpp -o cyclic-square/quadratic-round/lita/verify.run
cyclic-square/quadratic-round/lita/verify.run cyclic-square/quadratic-round/lita/square-{28,30,32,34,36,38,40,44}*.qoi
python3 -B certify_quadratic_lita_drift.py cyclic-square/quadratic-round/lita/square-{30,32,34,36}*-groups.json
```

The C++ pass reports all 1,544,804,416 size-34 coefficients checked, including zeros. Its overflow checks apply to every integer-pair arithmetic operation. The interval pass checks the exact source SHA-256, partition, literal factors, all arithmetic interval signs and drift inequality. Floating-point search only selected the tape. The generator is `cyclic_quadratic_lita_squares.py`, using `cyclic_quadratic_unit_lita.py` and the read-only existing signed chart files; it requires the existing Python environment for those imports.

The point of comparison is the independent signed native size-34 coefficient stream with 16,967 products and its most recent verified two-tail direct drift bracket (2.75971842904, 2.75971842906). Since the new input format is a quadratic order, the finite product counts are not compared as integer tensor ranks. The comparison is between actual division-free arithmetic exponents after exact ring simulation. Rational/field algorithms in other families may be stronger, and a complete global historical search is not part of this certificate.

Nothing was pushed or published.
