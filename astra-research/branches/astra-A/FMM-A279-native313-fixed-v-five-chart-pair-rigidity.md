# Fixed-V projective affine slice: complete classification and rank stability

For A255, hold all 275 anchor products and all 313 second factors `V` fixed. Consider the affine tangent space at A255, further fixing one nonzero entry of each varying `W` factor to remove the 38 obvious slot scalings. This is a linear slice, not a parametrization of the entire nonlinear fixed-V fiber. Its exact dimension is 7: A268 computes dimension 45 before the gauge, and A274 gives 7 independent gauge-fixed directions. Every point in the slice continues to satisfy all linear-in-parameter Brent terms. The remaining terms are homogeneous quadratics, since `V` is fixed and only `W,U` vary.

A276 recomputes the quadratic forms as sparse integer tensor products, not merely from the equation subset in A274. The exact RREF consists of

```text
p1 p3 = 0       p1 p4 = 0       p2 p5 = 0      p2 p6 = 0
p4² = p6²       p4 p6 = -p6²    p5 p6 = 0.
```

The square relations imply `(p4 + p6)^2 = 0`, hence `p4 = -p6` over Q, or over C. After that linear substitution the zero set is the independent-set complex of the five edges `13,16,25,26,56`, with `p0` free. Thus all exact points in this affine slice are the five 3-dimensional charts with free index sets `012`, `015`, `023`, `035`, `036`; all omitted coordinates except `p4=-p6` are zero. This uses all exact Brent equations, not sampled points.

Every chart has all three pair-projection ranks equal to 313. For each chart and projection, project out the unaltered columns, using the original independent 313 columns as a coordinate frame. The relative matrix on the altered slots is a square polynomial matrix `D`, augmented by the residual quotient rows `Q`. The chart's projection can be rank deficient only where `det(D)=0`. A276 stores each nonconstant determinant and the corresponding `[D;Q]`; every zero factor is a linear polynomial. A279 substitutes each of the 9 hyperplanes and checks full column rank symbolically by constant nonzero pivots, allowing constant rational row combinations to create such pivots. These are unit operations valid for all remaining parameters. The proof does not rely on genericity, finite samples, or numerical stability, and even excludes rank drop at multiple intersections of the hyperplanes.

Artifacts: `FMM-A268-native313-full-tangent-fixed-v.json`, `FMM-A274-native313-projective-tangent-quadratic-lines.json`, `FMM-A276-native313-fixed-v-complete-affine-branches.json` (plus its six `-minor` files), and `FMM-A279-native313-fixed-v-symbolic-unit-certificate.json`. Run the corresponding numbered Python scripts under the existing project Python. A275 separately records 65 new projective-contact states on some fixed-U or fixed-V lines, 28 ternary: A277 verifies five chosen points independently at all 194,481 integer Brent equations. These contact points can be useful as seeds for alternating axes, but neither a contact nor a pair-column obstruction is by itself a general tensor rank statement.
