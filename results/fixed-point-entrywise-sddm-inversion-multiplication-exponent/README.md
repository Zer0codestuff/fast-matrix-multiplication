# Entrywise SDDM inversion at the bounded-integer matrix multiplication exponent

A Las Vegas algorithm for all entries of the inverse of an invertible symmetric diagonally dominant M-matrix on a common ordinary fixed-point dyadic grid. Every positive entry is approximated from below to relative error at most epsilon; exact zeros stay zero. The result treats exponentially small inverse entries without expanding all arithmetic to their full absolute precision.

For every admitted exact bounded-integer matrix multiplication exponent a, the expected actual bit work is N^(a+o(1)) poly(b+log(1/epsilon)), with arbitrary fixed exponent slack. Here b is the ordinary fixed-point input width. Polynomially bounded integer inputs and inverse-polynomial accuracy therefore use the same exponent as exact bounded-integer multiplication. A direct three-bank symmetric SDDM reduction recovers exact bounded-integer products from the relative inverse, proving the converse in this numerical model.

The comparison is against Ghadiri–Nguyen–Yang, SODA 2026, [arXiv:2504.19054](https://arxiv.org/abs/2504.19054), Theorems 1.4 and 1.6: the previous bounds are Õ(mN) for SDDM and Õ(N^(ω+1/2)) for general RDDL, which also applies in the symmetric case. Using the same recent 9/4 integer arithmetic upper with fixed slack, this removes the extra half-power in the dense symmetric case. The new mechanism is weak-diameter relative Green control for absolute local inverse approximations, followed by a recursive size/precision tradeoff.

The exact-integer multiplication upper is external (including the 2026 Pass and Navot results); the conditional numerical 9/4 specialization is not a new ordinary matrix multiplication exponent or a formal real-rank lower bound. This theorem concerns ordinary fixed-point input, symmetric M-matrices and dense output, not arbitrary compact floating-point inputs, directed RDDL, signed cancellation, or hardware performance.

Proof in [PROOF.md](PROOF.md). Run `bash replay.sh` for the independently reviewed exact rational finite controls. These are mathematical checks, not a measured runtime benchmark.
