# The even-LITA grouped recursion supports a uniform P4 chart

This argument is over Q and concerns the exact even LITA chart used by the local `lita.py`, not arbitrary decompositions. Write `n=2d`, `d>=4`, with raw scalar rank `R=(n³+9n²+17n+12)/3`.

For every ordinary ordered edge `(i,j)` of the d indices, except `(0,1)`, its twelve rank-one products are cyclic rotations of four terms, whose triples of forms have the pattern

```
  E0=(−X,       Y,       Z)
  E1=( X,      pi,       W)
  E2=( T,       U,       V)
  E3=(−T,       S,      pi)
```

Here `X=c+d`, `T=a+c` in the source edge notation (lower-case d is its fourth Y coordinate in this line only). Multiplying rank-one factors by any transported nonzero signs/scales does not affect a shared projective factor. The `pi` form is `X0(i,i)+X1(i,j)+X2(j,i)+X3(j,j)−3g`, where `3g` is the same expression at `(0,1)`. Signed coordinate supports of the four blocks are disjoint, so `pi` is zero exactly at `(0,1)`. The ordinary expression has only the first and third triplets at this exceptional edge, which we can leave wholly ungrouped.

Use rotation convention `E_k[r]=(E_k.r,E_k.(r+1),E_k.(r+2))` modulo 3. For each `r∈{0,1,2}` take the four terms `E0[r], E1[r], E3[r+1], E2[r+1]`. They form an input-sharing path whose successive common legs are `−r` (X), `1−r` (pi), `2−r` (T). These paths partition the twelve products. Their middle colours occur once each per edge. Thus, for every even size, there are exactly `d(d−1)−1` explicitly constructed disjoint P4 packets of each middle colour. This is a lower bound on usable packets; possible additional factors or coincidences outside the named paths need not be ruled out. At n32 the independent full factor census exactly found these and no others. Total selectable pairs at most two per **named packet** irrespective of other products. Uniform always-safe single-axis chart picks `3(d(d−1)−1)`; full three-axis menu picks the two endpoints per P4, with total `6(d(d−1)−1)`.

The F89 and F90 recursion proofs extend directly with this packet census and the corresponding scalar rank. In F90 at each bounded-doubling state, select the two endpoint edges when both are allowed; otherwise use the sole allowed endpoint or its competing middle edge according to the smaller current dimension, or choose the allowed middle alone. The declared finite alphabet filters out transitions that would exceed the chosen latent cap. Any rational pressure supersolution gives the rigorous direct exponent via F89's potential.

No claim of a globally optimal post-LITA bound or a new generalized pressure inequality. The new structural step here is the uniform P4 packet identification and its adaptation to a direct, bounded-aspect exact recursive certificate.

## Exact finite-pressure brackets and even-size choice

For unregulated volume pressure, the best endpoint grouping contributes `R−4g+2g·2^(ω/3)` with `g=3(d(d−1)−1)`; no named P4 can give more than two terms grouped into pairs. `F93-GLOBAL-EVEN-P4-PRESSURE-SCOPE-INTERVAL-CERTIFICATE.json` brackets the best root over ordinary even sizes at n=30 in `(2.7550343536,2.7550343538)`. All others n=8,10,…,88 checked with rigorous interval signs; n≥90 follows from `R−4g≥n³/3` and `90^(3−ω)>3`. This is a pressure-model statement only.

For bounded states `(0,a,b)` with `0<=a<=b<=64`, let `p_i` be the successor from incrementing direction i, normalized by a common power of two. Given positive state weights u and `x=2^(ω/3)`, one pair of colour i shifts weighted cost by `delta_i=x u[p_i]−2u[p]`. At each P4 middle colour j the best change is the smaller of choosing its allowed middle alone, choosing every negative allowed endpoint, or choosing nothing. Different P4s are disjoint. Thus the minimal numerator is `R_n u[p]+c_n·κ_p(u,x)`, where `c_n=(n/2)(n/2−1)−1` and `κ_p` is the sum of those three choices. Its normalized row feasibility depends on n only through `beta_n=(n^ω−R_n)/c_n`; permitting different even sizes and menus at every state adds no upper advantage when one n maximizes beta.

In F94 at the numeric floor `2.75508430197432`, interval verification gives `beta_30>beta_n` for all n≠30 through 88; for n≥90, `beta_n<-12<beta_30`. The exact rational weight vector furthermore gives strict `R_30 u[p]+c_30 min_chart−30^ω u[p]>0` for all 2145 states. Hence there is no smaller certified pressure via this bounded alphabet and this chart family (including mixed even sizes and any choice of disjoint matching on each named P4), within error `10^-10` of the exact rational upper `2.75508430207432`. The proof certificate bounds powers by outward-rounded 220-bit Arb intervals with endpoints then used as rationals in all weighted inequalities. This is **not** a lower bound against other matrix multiplication algorithms, other support rearrangements, unbounded aspect, or schemes outside the named packets. Intended applications with smaller layout imbalance can use e.g. cap8 (ideal aspect 256), not the `2^64` certificate.
