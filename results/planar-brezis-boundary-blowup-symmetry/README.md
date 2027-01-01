# The planar Brezis boundary-blow-up symmetry conjecture

**Conservative significance 9/10, pure theory. Independently verified proof and exact replay; complete planar slice, not all dimensions.**

For any C¹ scalar nonlinearity f eventually nonnegative with positive primitive F satisfying the Keller–Osserman condition ∫∞ F^(-1/2)<∞, every classical solution Δu=f(u) in the unit disk with boundary blow-up u→+∞ is radial about its center and has strictly positive radial derivative at each noncentral point.

This is the unrestricted two-dimensional case of Brezis's conjecture, Costin–Dupaigne 1003.3578v1 Conjecture 1.6. No asymptotic monotonicity, convexity, bound on f′, or growth-ratio condition is used. It is not a solution in dimensions N≥3.

The original bridge is a planar affine C¹ compactness lemma with no reaction-size bound: the conjugate pseudo-gradient has positive Jacobian on its nonzero range, a target one-form integration yields vanishing nondegenerate derivative energy, and degree excludes very small exceptional gradient pockets. Keller–Osserman permits a sequence of controlled-primitive annuli, enough to perform the ordinary moving-plane argument in finite disks. A prior inverse-radius estimate is credited and has a transparent two-norm Volterra derivation.

Read the [complete immutable proof](source/README.md) and [independent review](REVIEW.md).

    shasum -a 256 -c SHA256SUMS
    bash source/replay.sh

Independent exact fixture replay: 329,952 rational checks, BYTE_IDENTICAL. The checks supplement rather than replace the continuous analytic proof. No numerical PDE, geometry/optimizer, GPU/LLM or measured hardware claim.
