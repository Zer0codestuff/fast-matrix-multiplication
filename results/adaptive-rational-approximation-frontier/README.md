# Exact lower-bound transfer for adaptive relative-error matrix multiplication

The earlier fixed-tape rational result does not cover algorithms that compare real values and choose their subsequent operations, memory accesses, or output order. This theorem handles arbitrary finite adaptive algebraic computation trees, even if the number of comparisons is uncharged to arithmetic work, with no bound on the number of possible branches. Randomization, divisions, singular behavior at zero product, and input-dependent execution paths are allowed.

Require a fixed positive probability of a relative error smaller than one, uniformly on inputs arbitrarily close to cancellation. The error norm may be **any prescribed output norm**, even dimension-dependent, without a norm-conditioning assumption. For rectangular shapes with inner dimension at least the smaller exterior (up to constant factors), we extract exact matrix multiplication tensor covers from a reachable execution path. The transfer preserves work and cache-traffic exponents. The unrestricted arithmetic transfer has only a logarithmic rank overhead; a two-level cache cover has total rank overhead at most a squared logarithm.

**The transfer is unconditional. The numerical exponent consequences depend on the named recent unrefereed exact spectral results.** In particular the square arithmetic lower is Ω(n^(9/4)/log n), cache traffic Ω(n²+n^(9/4)/(M^(1/8) log n)), and the earlier exact rectangular joint work/traffic exponent inequalities carry over. These are not new ordinary matrix multiplication exponents.

* [Adaptive Frobenius rank selection and memory-safe exact tensor transfer](FROBENIUS.md).
* [Norm-uniform strengthening, including heterogeneous comparison orders and rank-two gauge removal](ALL-NORMS.md).

The new proof uses full affine gradient fibers that are saturated by the eventual comparison branch, avoiding a union bound over branches. Each test's stabilized leading rational value becomes a coordinate of the map; the high-rank witness is then converted into an actual mixed derivative of a scalar objective streamed through the selected path. In the arbitrary-norm proof two Laurent limits and a shared homogeneous gauge give whole radial classes in convex sections. Removing the gauge from the Hessian costs rank at most two, preserving the original epoch resources.

The result strengthens the [earlier singular-rational transfer](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/92856b558018a9c44e465f871dd38ea35e5644cf/results/cancellation-approximation-frontier) from fixed tapes. The proofs compare current primary literature, including the adaptive continuous-measurement caveat. This is a joint project result, building on the team's earlier affine-gradient fiber, one-sided mixed-jet, reverse-epoch, and radial convex-section arguments.

Not covered: an input-unbounded number of free comparisons, arbitrary discontinuous primitives, the bounded-cancellation-only promise, or the two-long-exterior thin-inner regime. No claim concerns fixed-bit hardware performance or physical execution of the abstract reverse epoch cover.

Reproduce the exact finite structural tests with `bash replay.sh` (Python 3 standard library). The fixtures test true affine raw input products, positive and negative Laurent orders, actual branch signs, third coefficients, Gram ranks, affine saturation, heterogeneous gauge Hessians, and two-parameter polynomial coefficient extraction. Independent adversarial mathematical checks are distinct from these finite replays.
