# Bounded-peak reachability near optimal matrix multiplication rank

Given two exact ordinary square matrix multiplication schemes,
deciding whether flips, merges and plus moves connect them under
a fixed temporary product allowance is PSPACE-complete, even
when their size is within a subpolynomial factor of the optimal
exact tensor rank. This holds over every fixed finite field and
under the full physical symmetry quotient. On the known
characteristic-two 47-product seed family of side 4^h, the count
is 47^h+O(n² log n), where n=4^h.

This strengthens [the bounded-peak result](../bounded-peak-flip-graph/)
on unrestricted input sizes. The new argument pins almost all
scalar summands using only the allowed excess, then modifies a
fast recursive formula while paying only for its small-dimensional
correction. A uniform slow search for the fixed seed puts the hard
instances at n^(omega+o(1)) for the intrinsic exponent omega.
Using the externally established omega=9/4 gives n^(9/4+o(1)).
Neither the seed rank nor the matrix multiplication exponent is
improved here.

- [Fast compiler and excess-only pinning lemma](FAST-BOUNDED-PEAK.md)
- [Physical symmetry and intrinsic optimum](ORBIT-AND-OPTIMAL-EXPONENT.md)

## Replay

Run with standard-library Python 3:

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify_fast_compiler.py | cmp - fast-compiler-replay.jsonl
    python3 -B verify_orbit_guard.py | cmp - orbit-guard-replay.jsonl

The first check verifies all 262,144 coefficients of its 8-square
fixture by exact slice equality and affine-stencil cancellation,
plus all 4,096 coefficients of the published characteristic-two
AT47 seed. It tests only pairwise protection in the small fixture;
the proof supplies the arbitrary fixed packet/slack protection.
The second checks rank-band separation, exact high-rank stencil
shifts and the projective gauge test over three finite fields.
Both are local checks, not searches of an entire flip graph.

The bundled 47 triples are a compact replay of the known
[AlphaTensor characteristic-two formula](https://www.nature.com/articles/s41586-022-05172-4),
not a new seed. Each integer is the bit mask of one row-major
coefficient bank; the third bank is stored in cyclic trace order.

Data credit: Alhussein Fawzi et al., DeepMind Technologies Limited
(2022), [original AlphaTensor factorizations](https://github.com/google-deepmind/alphatensor/blob/main/algorithms/factorizations_f2.npz),
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The 4-square entry was extracted and re-encoded as JSON bit masks;
the factor coefficients are unchanged. The staged term set was
compared directly against the public source.
