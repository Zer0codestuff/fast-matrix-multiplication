# Arithmetic-optimal matrix multiplication needs sustained quadratic workspace

Consider formal exact square \(N\times N\) multiplication over any field in the read-only-input, write-only-final-output scalar model of the [peak-workspace theorem](../README.md). The writable workspace can change arbitrarily during the schedule. In addition to total arithmetic work \(W\), measure **cumulative writable space** \(C=\sum_g S_g\), where \(g\) ranges over arithmetic operations and \(S_g\) is the number of live writable scalar words immediately before \(g\). Read-only raw inputs do not count as writable space. Even if queries, free copies, final writes and discards are not charged to \(W\) or \(C\), they do not let an arithmetic-optimal tape evade the following bound.

For each fixed \(\eta>0\), a tape with \(W=N^{9/4+o(1)}\) executes \(\Omega(N^{9/4})\) arithmetic operations with \(S_g\ge N^{2-\eta}\), for all sufficiently large \(N\). In consequence the optimal cumulative-space exponent among arithmetic-optimal tapes is exactly \(17/4\). This is not a statement about a brief peak or the amount of storage reserved but unused.

## Finite threshold statement

For \(1\le M\le N^2/8\), define
\[
  B(M)=N\sqrt M\exp\!\left(\frac{(\log M)^2}{16\log N}\right).
\]
For an absolute small \(c_0>0\), if
\[
    W\ \le\ c_0\,\frac{N^2}{M}B(M),
\]
then at least \(\Omega(N^{9/4})\) arithmetic operations occur with more than \(M\) live writable words. In particular \(C=\Omega(MN^{9/4})\). The implicit constants are absolute. Here and below a fixed finite collection of tiny sizes can be excluded or handled by decreasing constants.

### Proof

Use the finite output-reader lemma of the peak theorem: an \(s\)-dimensional space of output readers of the ordinary product has geometric border rank at least \(B(s)\). A time interval starting with at most \(M\) writable words and emitting \(e>M\) final output entries has work at least \(B(e-M)/3\). To see this, mixed derivatives of its \(M\) initial live words span at most \(M\) propagated directions on these outputs. The annihilator gives at least \(e-M\) independent readers, and each local multiplication or quotient adds at most three separated rank-one mixed terms. A mid-interval input reread has no mixed part; a past finalized output cannot feed the interval. This is purely a local work statement and makes no assumption on the workspace inside the interval.

Call a boundary low if its writable space is at most \(M\). Begin at the initial low boundary (there is no input-dependent writable state initially). Starting at a low boundary, wait for the \(2M\)-th prescribed final emission and then stop at the first low boundary at or after it. Repeat. If not enough outputs remain for a complete segment, ignore the remainder; it contains fewer than \(2M\) outputs. Append a free clear of all state at the end if needed, so every waiting rule that reaches its \(2M\)-th emission has a stopping boundary. Take one output emission per event, inserting unary serialization if needed.

A light segment has \(2M\le e\le4M\) emissions and costs \(B(M)/3\ge e B(M)/(12M)\). Thus under the stated work budget the light segments together own at most \(12c_0N^2\) output entries. The discarded suffix owns fewer than \(2M\le N^2/4\). For \(c_0\le1/48\), heavy segments own at least \(N^2/2\) entries.

In each heavy segment the \(2M\)-th emission is followed, before the next low cut, by at least \(e-2M>e/2\) more emissions. Take the interval from the **last low boundary at or before** the \(2M\)-th emission's following boundary, up to the segment end. This is one high-workspace excursion (all its interior boundaries have more than \(M\) live words), starts with at most \(M\) writable words, and has \(e_h\ge e-2M>2M\) emissions. These intervals are disjoint because they lie in different segments. Their work is at least \(B(e_h-M)/3\). The square function \(B(d)/d\) decreases on \(1\le d\le N^2\), as the logarithmic derivative is \(-1/2+\log d/(8\log N)\le-1/4\); in particular \(B(d)\ge dN^{1/4}\). Each excursion therefore costs at least \(e_hN^{1/4}/6\) arithmetic gates. At most its first gate can be charged at a low boundary. The total \(e_h\) over the disjoint excursions is at least \(N^2/4\), and subtracting one per excursion is negligible relative to \(\Omega(N^{9/4})\). This proves the claimed high-space work bound without charging free events.

Take \(M=\lfloor N^{2-\eta}\rfloor\) for \(0<\eta<2\). The threshold scale \(N^2B(M)/M\) has exponent \(9/4+\eta/4+\eta^2/16\), so any arithmetic-optimal tape satisfies the threshold for each fixed \(\eta\). Letting \(\eta\) be arbitrarily small proves cumulative exponent at least \(17/4\). A depth-first fixed-base exact bilinear recursion with the known \(9/4\) exponent uses \(O(N^2)\) live words for any fixed exponent slack, and emits all answers only when finalized. It gives the matching upper exponent. More generally the same finite threshold gives a tunable cumulative lower for superoptimal arithmetic budgets. No matching intermediate-budget upper is claimed.

## Prior and replay

[Beame–Kornerup, *Cumulative Memory Lower Bounds for Randomized and Quantum Computation* (ICALP 2023)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2023.17) and [Beame–Kornerup–Whitmeyer, *Quantum Time–Space Tradeoffs for Matrix Problems* (SIAM J. Comput. 2026)](https://doi.org/10.1137/24M1710164) study cumulative query or bit-state memory rather than live writable scalar memory charged at arithmetic gates. The result here charges arithmetic gates and rules out attaining the optimal work with only brief peaks of nearly quadratic space. The peak workspace proof and Li's untwisting supply the output reader bound; no new query theorem, no bit-precision claim, and no new arithmetic exponent. 

Run `bash replay.sh` from the package root for the low-cut segment checks and the finite derivative comparison. Proof of the asymptotic result is not inferred from the finite checks.

