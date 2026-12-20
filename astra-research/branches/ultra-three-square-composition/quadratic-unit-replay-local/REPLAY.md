# Standalone replay for the size-34 kernel

Run from this directory (Python standard library, clang++ or g++ with C++20, gzip):

```sh
gzip -dc square-34-m16895-trace-14.qoi.gz > square-34-m16895-trace-14.qoi
c++ -O3 -std=c++20 verify_brent.cpp -o verify_brent
./verify_brent square-34-m16895-trace-14.qoi
python3 -B verify_packets.py square-34-m16895-trace-14-groups.json
```

The first check certifies all 1,544,804,416 size-34 split Brent equations over Z[u]/(u²+14u+1), with 39,304 nonzero coefficients. The second certifies each of the 897 packets, the pressure signs and an interval drift margin above 0.000122. The witness stores one integer pair for the scalar and one pair per nonzero factor coordinate. Its first line is (size, slot count, trace of u), and every following line lists a scalar pair followed by three sparse factors. Each factor is its length followed by that many triples (coordinate, constant, coefficient of u). Coordinates use row-major A, B and trace-dual C. The packet file supplies the SHA-256 of the uncompressed witness.

Here is the arithmetic complexity argument used by the verifier. A packet of width w is an exact image of a kernel that scales ideal matrix dimensions by 1/34, with one axis multiplied by w. Since the largest width is 33, choosing block lengths by ceilings and padding causes only a constant absolute error relative to ideal dimensions. Rotate the packet profile at each call so its prescribed sides are in sorted dimension order. One has `sum rho^t = 1` for `rho=w/34^3` and `t=e/3`. With `u=t−eps`, the checker verifies `sum rho^u > 1`, `u>2/3` and `kappa≥2(1−u)`. For sorted log dimensions x, set `Psi=sum_(i!=j) exp(kappa(x_j−x_i))`. The coefficient of each ordered forward gap under the tilted packet sum minus its parent value is the corresponding certified forward drift. The two adjacent forward exponentials sum to at most one plus the outer forward exponential. The three inverse-gap exponentials are bounded by one. Therefore the certificate `g_02+max(0,g_01,g_12)<0` yields `sum rho^u Psi_child−Psi ≤ −theta Psi+C` for positive constants theta and C, independent of the aspect ratio.

If V is ideal volume, the potential `A V^t + B V^u(Psi−K)` then pays for the recursion. Select K so `K(sum rho^u−1)≥C`, and A≥BK. Its drop at any internal call is at least `B theta V^u Psi`. When the minimum ideal side m≥1 and the aspect ratio is a, the largest face divided by V^u is at most `m^(2−3u) a^(2(1−u))≤Psi`, which covers linear encoding and decoding. Stop when m<34; each reached ideal side is still at least 1, and direct terminal multiplication has cost O(V), with `V^(1−u)≤34^(3(1−u))Psi`. Choosing B sufficiently large pays for both. The initial square gives O(n^(3t)) operations. The exact interval arithmetic certifies the strict numerical premises, not only a floating-point root approximation.

Finally use the central quadratic ring simulation in the README. Its cost is a uniform constant per operation, so the same exponent works over every base unital ring, including Z. The displayed finite rank is over the quadratic order, not over Z. The grouping and pressure antecedent is Kauers–Moosbauer–Wood, arXiv:2602.11041; this result uses the earlier signed-LITA direct drift certificate with a different kernel.

The historical comparison in the README is scoped to the prior independently rechecked integer signed-LITA direct construction. No world-priority or best-known general division-free exponent is claimed.
