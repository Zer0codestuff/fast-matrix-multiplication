# Output rank and the full adaptive matrix multiplication query-state frontier

**25 December 2026 — research theorem, not an arithmetic runtime or hardware benchmark.**

For two read-only matrices of order N, suppose the **product**, not either input, has rank at most r. Put b equal to the smaller effective peak and augmented-average writable word budget (one compact word has logarithmically many bits). The joint query/state frontier for explicit write-once output is

`T = ÕΘ(N² + N³ min(b^(-1/2), r/b))`

where ÕΘ suppresses logarithmic factors. This describes adaptive computation and cumulative state as well as peak storage. For r=1 the variable part is N³/b; for high rank and b≤r² it is N³/√b. The exact finite-field statement has the sharper lower bound detailed in **FIELD**. At the unrestricted-rank endpoint, existing classical and quantum time-space/cumulative results of [Beame–Kornerup–Whitmeyer, SIAM J. Comput. 2026](https://homes.cs.washington.edu/~beame/papers/quantum-matrix.pdf), including Corollary 5.6, are credited, not rediscovered.

The same curve is proved across these precise interfaces:

* **Finite field, exact multiplication:** bounded-error classical and quantum raw entry access, polynomial-size field of cardinality at least a constant times N, all promised output ranks including known exact rank. An exact Las Vegas classical upper with bounded per-trial queries matches the lower up to logs.
* **Ordinary compact signed integer multiplication:** matching classical frontier with no reduction of the hard problem to modular products. No quantum normal-integer lower is asserted.
* **Arbitrary interleaved labeled output bits:** same soft exact bound for binary extension fields with a standard linear coordinate encoding, and for fixed-width binary ordinary integer output in the classical model. Not a compressed or symbolic output representation.
* **Robust approximation:** the full curve persists for sufficiently small absolute constant global Hamming error over the stated fields (classical and quantum) and sufficiently small absolute constant relative Frobenius error over ordinary signed integers (classical). Relative error is to the **output**, not the product of input norms. The hard inputs may have severe cancellation.
* **Numerical output rank:** for compact signed dyadic inputs on a bounded ordinary grid, at fixed small ε>0, the promise `||M−M_r||_F ≤ c ε ||M||_F`, M=AB, suffices for the matching classical approximate-output upper with error ε||M||_F, without an exact rank or spectral gap. The robust integer exact-rank hard family is a subset of this promise and supplies the matching lower. This is a raw-query/state result: local arithmetic may cost more than the query count.

All bounds assume counted live writable bits/qubits, immutable inputs and explicit once-only labeled outputs (no readable spill). No new ordinary MM exponent, input-norm-relative error guarantee, bounded cancellation assumption, quantum ordinary-integer result, native hardware or arbitrary exponent-spread claim.

The proof combines exact two-axis masking of a low-rank signal and polynomial-method selective-output bounds in the field case, short integer lattice translations for the classical ordinary-integer case, robust graph sampling, and reverse interval charging for cumulative memory. Matching upper bounds use streamed folded rank certificates and, for numerical output rank, streamed ridge-leverage CUR selection and a small independent middle estimator. Prior matrix multiplication query-space, polynomial methods, hypercontractivity, lattice transference, folded identity testing, and randomized CUR/approximate products are credited in the proofs.

## Proofs and reproduction

- [Finite-field exact quantum/classical frontier and rank-one upper](FIELD.md)
- [Ordinary compact integer classical frontier](INTEGER.md)
- [Exact interleaved bit output](BIT-ORDER.md)
- [Rank-one robust subcase](RANK-ONE-ROBUST.md)
- [Full-rank-range robust approximation frontier](ROBUST.md)
- [Numerical output-rank matching approximate upper](NUMERICAL.md)

Independent hostile proof reviews covered all of these scopes. The seven exact check programs and frozen outputs reproduce through `bash replay.sh` (Python 3 standard library). They check concrete identities and finite controls only; they are not performance experiments or a substitute for the general proofs.
