# Private handoff: search-complexity breakthroughs, not a rank record

Principal integrated theorem: C887 (after C881/C882/C885/C886, with D680/D682/D684–D686). For each fixed finite field K and fixed rational 0<α<2, use ordinary exact N-square matrix multiplication scripts as vertices and permit a move to replace up to floor(N^α) rank-one products by the same number without changing the computed tensor. Both of the following are PSPACE-complete on explicitly provided inputs:
1. reach a specified same-count target, even up to the **physical** multiplication symmetries;
2. reach a state from which a usual shared-factor reduction, or a smaller exact packet refactor at the same local arity limit, is possible. Positive routes can use a literal two-to-one merge.

This is not a result about the arithmetic complexity of multiplying matrices, an improvement to ω, a practical search-performance benchmark, or an algorithm using fewer scalar multiplications. It is an obstruction to worst-case local search. Arbitrary temporary increases, the connected component of the canonical standard algorithm, and arbitrary nonlocal count-decreasing operations are outside the statement. “Almost quadratic” refers to the dimension parameter N, not to the total number of terms in the supplied tape.

Why the proof is not just the original two-product result repeated:
- literal packet isolation using k-wise exterior banks and high-girth projection covers genuine arbitrary k-term replacements;
- C885's A/B span barriers in the first-reduction problem block interactions even when the trigger is a linear combination of several terms, not just a repeated literal factor;
- D680/D682/D685–D686 rank labels and duplicated low-dimensional support give the genuine symmetry quotient, not labelled lists;
- the two independent finite-field feature constructions of C883/C886 and D686 keep the protecting features O(k log N), which is the reason arities N^(2−δ) fit.

Count tradeoffs:
- Fixed k: D682 and D683 give additive O_k(m) over a prepared exact k-wise independent recursive benchmark with exponent arbitrarily close to ω_K. D680 delivers the original two-product case with twelve strict rank guards and O(1) guard corrections. D681 and D686 show exact-level padding where stated.
- Growing k: C887 gives O(N^(ω_K+ε+3α) + N^(1+4α+η) + N^(1+4α)log N) after selecting a fixed seed; it is not subcubic everywhere. For α=1/20 the elementary Strassen exponent already gives a subcubic regime without relying on a recent ω value.
- Large square fields: D687 gives O(k) terms per protected anchor by an explicit Riemann–Roch construction (order-optimal for this coating class), enabling α=3/5 with subcubic input count when ω_K<2.4. This is separate from the α<2 finite-field theorem. It does not apply to F2. D688 kills a naive per-symbol additive basis descent by a Moore-antipodal support obstruction; it does not prohibit other binary constructions.

Independent replay references:
- D680: guard/feature modules in GF(2), GF(3), GF(5), 240 stencil positions per field, exact scalar moments.
- D682: 198,180 marker-basis combination tests, not whole source-reduction enumeration.
- D683/D686: 108 ternary aggregation moves verified coefficientwise, 37,500 independent-family tests and 280 exact grid-moment tests. C885 has the stronger whole private gate replay for H=1,3,5, and more efficient single-source geometry.
- D687: GF64 elliptic curve over y²+y=x³, 80 affine eval sites, k=3,8,16,20,24; respectively 15,29,53,65,77 retained weighted nodes. All basis triples matched exactly. This is a finite positive-genus fixture, not a replacement for the tower theorem.
- D688: 3,031,552 standard normal-generator checks (negative control); proof generalizes beyond those choices.

Subsequent strict-ternary update D690: when only tags (not node monomials) are distance-encoded, integer signed cube exactness survives and literal strict ternary reaches alpha<2/(1+log_2(27/4))≈0.5326, unlike the characteristic-dependent D686 feature. See the exact GF16-tag plus Z-moment replay.

The working artifacts are in this branch and the named C branch. No external publication, push, or edits to shared branches.
