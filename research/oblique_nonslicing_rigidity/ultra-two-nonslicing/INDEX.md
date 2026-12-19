# Matrix multiplication: exact composition and its limits

This research studies ordinary matrix multiplication. It does not claim a
new unrestricted exponent or solve the 313-product benchmark.

* [Coded output proof and the small benchmark](coded-evidence/README.md).
  Full exact factors show **3×8×9 in 160** against the pinned 162 entries,
  and **28×42×58 in 30,831** versus the local comparison 32,146. In the 160
  case a second implementation checked all coefficients over the rationals.
* [Two-axis encoding](biaxial/README.md). Arbitrary output decoding for
  separately sketched inputs improves rectangular counts. Full coefficient
  audits include **26×39×72 in 33,700** versus 34,546, and **28×42×77 in
  41,094** versus 41,505. See its coverage proof for unequal-size jobs.
* [Complete uniform classifier](biaxial/saturated/ALL-SLACK.md). An
  exact reflection switches product-space covering and packing. Balanced
  incidence geometry closes the decision over every infinite field. The
  strongest directly audited gain is **26×45×62 in 33,667** vs 34,871.
  The [saturated witness directory](biaxial/saturated/README.md) includes
  exact **26×39×90 in 42,125** and **26×40×65 in 31,788**.
* [Small finite fields and division-free optimality](biaxial/finitefields/README.md).
  Exact parity with a correctly colored incidence graph attains the volume
  limit over every field when a leaf axis is 1, and after integer grouping.
  The finite verification packet removes small-field uncertainty in its
  certified width cube; it does not assert an unbounded classification over
  small fields. The all-field statement for one to four calls is unbounded.
* [Characteristic selectors and binary/ternary border separation](biaxial/primecontexts/README.md).
  Any subset of eight selected prime characteristics can obstruct an exact
  otherwise attainable volume-tight primitive-call instance. The combined
  48×2,849×p product has **22,792** border calls in all fields but cannot be
  exact at that budget in characteristics 2 or 3. Coordinate-exact needs
  **22,800** there. Separate binary and ternary Laurent factors are checked.
* [Exact–border gap approaching two](biaxial/double-floor/README.md).
  Proper fixed-shape inner calls have a field-independent exact rank floor;
  at equality heterogeneous widths must pair to cover the contracted
  dimension. Sharp families also have a [conditioning exponent
  tradeoff](biaxial/double-floor/CONDITIONING.md): at D+1 border calls
  component weight must grow as error to the power −(D−1), and it
  takes 2D calls for an exact wrapper.
* [Exact native-field pole penalty](biaxial/native-pole/README.md).
  At D+1 proper border calls and residual order k, the optimum maximal
  pole is (D−1)k + Σ_j floor(D/q^j) over F_q, with zero additive penalty
  over infinite fields. The block determinant proof also gives sharp
  real amplification on every call and an inverse-angle penalty.
* [Proper-subproduct obstruction](README.md). At the pinned small rational
  prices no independently billed proper separately sketched-call composition
  equals 7×7×9 multiplication below 320, even with arbitrary linear output
  decoding. At price 313 its maximal reshuffled rank is 431 of 441. This is
  **not** a lower bound for tensor rank or a challenge to the 313 algorithm.

Read comparison scope separately from proof checks. Several archives are
larger than five million bytes and deliberately local-only. Reproducible
emitters and hash/verification receipts are supplied for those archives.
No external repository was modified or published.
