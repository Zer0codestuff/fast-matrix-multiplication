# The fixed-first-factor c411 chart is smooth of dimension 204

**Pinned object.** The 63-product integer decomposition of 3×3 by 3×9
matrix multiplication in local source
naive_addition_reduced_ZT/3x3x9_m63_c411_ZT.json. This result is about
the variety obtained by freezing its 63 first-factor linear forms. It
does not claim uniqueness, a lower bound of 63, or smoothness of the
full three-factor decomposition variety.

Let X be the affine Q-scheme of the 3,402 remaining B,C coefficients
whose 63 triple products equal the matrix multiplication tensor. Let x0
be the pinned decomposition. There are exactly 27 common-A pairs and
nine singleton groups up to scalar.

## Exact chart and tangent comparison

1. F193 computes the full three-factor linearization (rank 3,682) using
   a nonzero modular minor and lifts its entire 287-dimensional kernel
   independently and exactly over Q. Restricting that kernel to zero
   changes in the first factor leaves dimension 204. This is the
   Zariski tangent dimension of X at x0.
2. Within each common-A group the ordinary GL_r rank-factorization
   changes act algebraically; the fixed one common A form absorbs the
   original scalar weights. Summed local parameter dimension is
   27×4+9=117. The global GL_9 action on the long coordinate simultaneously
   transforms the B and C legs inversely, contributing 81 parameters.
   Scalar global action is a local diagonal rescaling. Their derivative
   span has dimension exactly 197: upper bound 117+81−1, attained by
   rank 197 over the prime 65,521. These directions integrate by the
   named group operations, not just linearization.
3. F228 constructs a single exact seven-parameter rational family with
   denominator

       (1+x1)(1+x2)(1+x4)(1−x5)(1−x6)(1+x7)
       ×(1+x7+x1*x7)(1+x4+x7+x1*x7).

   Its base at the origin is x0. All numerator coefficients are integers;
   multidegree bound [4,2,1,3,2,2,4] and total degree at most12. Testing
   the 781 touched tensor-coordinate identities after multiplying by
   the squared denominator is an exact polynomial check. There are
   seven first derivatives, each checked over Q against a representative
   of the complementary tangent space (indices 63,73,74,91,96,105,127).
   The covariance terms in the last two factors are needed: simply
   guessing a product of one-dimensional denominators did not work.
4. Compose the seven-parameter family with the local and global gauge
   actions. The resulting rational map, defined at the origin and
   identities, has differential of rank 197+7=204. Its irreducible
   source image therefore has closure of dimension at least 204 through
   x0 (Jacobian rank lower-bounds image dimension in characteristic
   zero). At a closed point of this irreducible image closure its local
   dimension is its dimension. Hence dim_x0 X ≥204, while the tangent
   bound is 204. Equality of Krull and embedding dimensions makes the
   local ring regular, hence smooth over Q at the Q-rational point x0.

Thus all fixed-first-factor tangent directions are supplied by genuine
algebraic motions in one chart after gauges are included. The statement
does not extend to an arbitrary other decomposition or to moving the
first factor.

## Reproduction

- Full exact rational numerators: F228-C411-FULL-SEVEN-PARAMETER-EXACT-CHART.json.
- F231-C411-SEVEN-PARAMETER-INDEPENDENT-VERIFICATION.json does a separate
  mixed-radix encoding into Z[t]. The radix is strictly larger than each
  coordinate degree after pairwise multiplication, so a univariate
  polynomial equality proves the multivariate coefficient identity
  without evaluating at special parameter values.
- The finite regular arithmetic searches and the multi-Laurent tests
  are separate experiments. No rank-62 witness was found by these
  checked menus. No publication or external upload.
