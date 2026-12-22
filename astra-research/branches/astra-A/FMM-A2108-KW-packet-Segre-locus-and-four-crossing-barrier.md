# A2108 — Exact binary Segre locus of the three packet envelopes; four crossings cannot yield 152

Pinned source: strict integral six-square 153 tape A2031/A2033,
certified packet data A2052. The result is a statement about **any**
shortening of this chart indexed by the number of products outside its
129 packet spaces. It does not claim that 152 is globally impossible.

## 1. Complete rank-one locus in each 187-dimensional envelope

Let E_A=⊕_p (B_p⊗C_p) in F₂^(36×36), and define E_B,E_C similarly.
A2106 enumerates the exact rank-one locus of each E, finding precisely
**441** rank-one matrices each, all internal to one of the packets.
No cross-packet line occurs. (Over F₂ a nonzero rank-one matrix has a
unique pair of nonzero factors, and projective lines have one nonzero
vector.) This uses the full packet envelopes, not just the native
153 product pairs or their paired span.

Enumeration proof: row-major echelonize E. For leading nonzero row i of
a rank-one matrix, that row v is a combination of the pivot generators
whose leading row is i; every nonzero possibility is enumerated. Hold
v fixed for the rest of the matrix. At each subsequent row j, the only
possible physical row is 0 or v. After the unique echelon coefficients
forced by the earlier rows, either choice is feasible exactly when its
row residual reduces to zero against the generators with leading row j.
Proceed with the remaining higher rows and record an exact pair only at
the bottom. This recursion is exhaustive and no rejected branch can
be repaired by a later pivot. 798,318 nonzero leading rows in each mode,
1,093,887 recursive states. Transpose+reverse coordinates, use different
elimination insertion order, and rerun: 1,577,898/2,232,214, reproducing
all 441 factor pairs entrywise per mode. A2052 independently supplies
directness of E and native envelope dimensions.

## 2. Saturated-mode exclusion at *any* mixed-product count

Given a shorter tape, D_p=T_p−T'_p as in A2102, with each T'_p its sum
of internal products. Their sum D is represented by m crossing terms,
while Σ rank(D_p)>m. In each mode the intrinsic marginal of D_p is a
subspace of that of D, by contraction against the other two direct
paired envelopes. Let d_A,d_B,d_C be D's actual marginal dimensions.
If, say, d_A=rank(D)=r, an r-term minimal representation has independent
A factors; contracting onto their duals isolates each of its rank-one
B⊗C pairs in the contraction space of D, a subspace of E_A. By §1 each
pair belongs to one packet. Group the r summands by that packet and
project onto the direct E_A components. The groups represent the
actual D_p, so Σ rank(D_p)≤r≤m, contrary to shortening. Consequently

    max(d_A,d_B,d_C) < rank(D) ≤ m

for **every** shortening, even if the replacing tape completely
refactors all internal terms or uses arbitrarily many crossings.

## 3. No rank gain when all three marginal dimensions are at most three

Since D_p marginals are pairwise disjoint, if two or more D_p are
nonzero all intrinsic dims are ≤2. A non-rank-one D_p must have ≥2
marginals of dimension two, and there is at most one such large packet.
If it coexists with two singleton residuals, in each large axis the
three parties occupy a common ≤3-dimensional space: both singleton
vectors are outside the large plane and their sum is a nonzero line in
that plane. This is a physical 3-circuit of the same three packet IDs in
two different modes. The full A2103 circuit census has 68 three-circuit
supports per mode and the three support sets are pairwise disjoint.
Therefore at most one rank-one residual can coexist with a large D_p.
That remaining singleton can be peeled at cost one: split its line
from the other tensor in one mode, use one product in a decomposition
to remove that slice, then retract along its separate line in another
mode to recover the other tensor exactly. This proves additivity.

If all D_p are rank one, any five active packets would need a true
rank-≤3 line assignment in every mode. A2105's complete physical
circuit join gives 168 five-packet overcovers already at dimension
≤4; A2107 checks all actual lines in every packet and none has dimension
≤3 simultaneously in all modes. An even simpler independent check:
any four active packets in dimension ≤3 give a 3- or 4-circuit on a
subset of those same four IDs in each mode; the three-way exact join
of 3/4-circuit supports has zero four-set, so ≥4 active is impossible.
For at most three rank-one residuals there is no rank loss: a
three-dimensional factor is its own flattening witness; otherwise
three pairwise-distinct F₂² lines in every mode give the irreducible
pencil x²+xy+y² of A2102. This excludes every shortening with all three
dimensions ≤3, regardless of how D is decomposed.

Combining §§2–3, **any shorter binary tape satisfies m≥5** and
4≤max(d_A,d_B,d_C)<rank(D)≤m. This also applies to the actual reduced
nonzero tape of any integral ≤152 algorithm, but not arbitrary Q-only
formulas whose denominators prevent reduction. No global optimum inferred.

## Local artifacts

- `fmm_a2106_full_paired_envelope_rank_one.py` and its `--dual` run;
  fwd SHA `53209f3d...`, dual SHA `9c0569c5...` in
  `FMM-A2106-full-paired-envelope-*-result.json`.
- `fmm_a2103_quad_crossing_native_circuits.py` captures all 3/4/5
  circuits using disjoint-packet pair+singleton/pair/triple XOR joins.
  A length-3/4/5 relation on distinct nonzero lines is a circuit;
  otherwise one side of a proper split would contain ≤2 lines.
- `fmm_a2105_native_five_overcovers.py` and
  `fmm_a2107_four_crossing_margin_triples.py` capture five-way line
  verification; SHA `25ef2f67...` for the latter result.

Next: classify m=5 for retained actual packet residuals (all dims ≤4,
at least one dims4, hence paired spans in a *one-dimensional extension*
of the appropriate envelope); or exploit an extension whose new
rank-one dyads support a genuine shortening. This is a different
geometric problem from the already closed envelope and flip-only shell.
