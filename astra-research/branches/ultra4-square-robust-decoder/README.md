# Exact robust recovery of ordinary matrix multiplication

Private Mac research checkpoint, 20 December 2026. No publication or push. No new square multiplication rank was found in this branch.

## Main result

[Worst-case list decoding](WORST-CASE-LIST-DECODER.md) finds every native ordinary square multiplication completion whose error has two arbitrary, possibly unknown marginal ranks at most \(r<n\). Over the stated large finite fields, it enumerates the native list exactly; it has at most \(12\lfloor n/(n-r)\rfloor^3\) entries. Over \(\mathbf Q\), every native rational completion is found, and any extra rational outputs are explicitly certified only geometrically by the bounded-extension charts. The randomized polynomial algorithm uses standard exact circuit factorization and determinant equivalence. There are no sparsity, random-defect, small third marginal, or low-error CP-rank assumptions.

[Unmarked worst-case uniqueness](UNMARKED-DECODER.md) holds for \(2r<n\), sharp at \(\lceil n/2\rceil\). [Three-chart certified uniqueness](THREE-CHART-CERTIFICATE.md) holds up to \(r=n-1\) if each observed slice determinant has a unique degree-\(n\) factor. That condition holds on a nonempty Zariski-open subset of the two-marginal error variety, so it gives generic exact recovery even when the two modes are unknown. [Two-chart derivation](TWO-MARGINAL-DECODER.md) gives the determinant factor, clean ruling and auxiliary off-diagonal recovery; list decoding supersedes off-diagonal recovery as the general algorithm. The initial ROBUST-CHART-DECODER.md is retained as historical scratch and is superseded; it has an author-credit error corrected in TWO-MARGINAL-DECODER.md.

After two charts and one recovered junction, the observable pencil is a repetition \(I_n\otimes M\) plus rank-\(r\) error. Compression by two *symbolic* vectors exposes the unknown coefficients of M as a single high-multiplicity eigenvalue polynomial. Exact factoring gives every possible M without needing the error to saturate an off-diagonal block.

## Reproduction on the Mac

From this directory, the pinned Python environment already includes NumPy and SymPy:

    PY=../neon-lita-omega/.venv/bin/python
    export OPENBLAS_NUM_THREADS=1
    "$PY" -B list_spectral_replay.py
    "$PY" -B unmarked_generic_replay_v2.py
    "$PY" -B two_low_replay.py
    "$PY" -B generic_replay_v3.py
    "$PY" -B repeated_spectral.py
    "$PY" -B hybrid_slice_replay.py
    "$PY" -B three_chart_local_replay.py

Results:
- The exact rational compressed-spectrum fixture has three genuine completions at \(n=3,r=2\), with all 2,187 coefficients checked. A separate rational fixture rejects an apparent eigenvalue factor on exact error marginals \((4,4)\).
- The fully blind unmarked \(n=3,r=2\) replay has error margins \((4,2,2)\). It factors all three observed determinant pencils over Q (degrees \(3\) with multiplicity 3, and \(3+6\) in each other mode), then reconstructs the charts and the 729 true coefficients over F251. The only verified pair is B,C. The first attempt's fixed A basis was not sufficient; the pinned replay retries basis choices.
- The larger supplied-chart replays with unknown junctions give all 262,144 coefficients at \(n=8,r=7\) and actual margins \((49,7,7)\), and all 531,441 at \(n=9,r=8\) and margins \((64,8,8)\). They do not claim to implement large multivariate circuit factoring.
- An independent deterministic repeated-matrix decoder below the half-radius uses characteristic polynomials of scalar compressions and a gcd with derivatives, rather than random skeleton completion. It replays the fully blind \(n=3,r=1\) fixture, larger supplied-chart fixtures, 72 standalone coefficientwise tests, and a nonsemisimple error.
- The local-algebra falsification scripts enumerate all \(3\times3\) block matrices over F2 and F3 for the intertwiner bound, all 28,224 invertible transpose-sandwich pairs over F2 at size 3, and exact one-junction quotient checks through size 8. Proofs do not depend on these samples.

Ultra3 checked the fixed-chart projection lemma, including the alternating-space obstruction. Ultra6 independently checked the compressed spectrum/list count and the distinction between native and geometric rational certification. Primary comparisons are the exact DET extraction of Ankit Garg, Nikhil Gupta, Neeraj Kayal and Chandan Saha ([ICALP 2019](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2019.62)), and the *uncorrupted* trace-IMM equivalence of Janaky Murthy, Vineet Nair and Chandan Saha ([arXiv:2006.08272](https://arxiv.org/abs/2006.08272)). A narrow public-record look found no directly matching title. This is not a full priority review, and no global novelty claim is made.

## Separate direct \(8^3/335\) effort

On the exact pinned rational DPS48 four-square source, the fine labels 0,25,27 have opposing marginal ranks \((2,3,3)\); the first factors satisfy \(A_0-A_{25}+2A_{27}=0\). Their lift through the seven Strassen coarse terms is equivalent to the 21-product packet implementing \(XY_1,ZY_2,(X+Z)Y_3\) on 2-square matrices. A 20/Q replacement would give 335/Q. The direct exact packet has 1,152 verified coefficients. No 20-product witness was found. The two modular scouts each tried 1.2 million proposals (786,482 and 944,883 distinct states), 480 rank-20 numerical starts did not give an exact candidate, and 8,000 oblique physical restrictions across 193 archived sources gave no candidate even modulo the scout prime. None is a general lower bound. Original 336/Q sources are untouched. Reproduction for the exact packet and scout settings is distributed in triple_packet.py, triple_walk.cpp, triple_numeric.py and oblique_triple_v4.py.

