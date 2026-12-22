# A2120 — Uniform physical residual dimension ≥6 for any shortening of the binary KW chart

This is stronger than increasing a flip radius. In any exact binary
formula of width <153, after coloring every internal term by the pinned
A2031/A2052 packet spaces, write D for the sum of remaining crossing
terms (equivalently the sum of the 129 packet differences). Then

    6 ≤ max(d_A(D), d_B(D), d_C(D)) < rank_F2(D) ≤ number of crossings.

Thus any shorter tape has ≥7 genuine crossings, but the left inequality
is independent of the total crossing count. No exact 152 or global
rank lower bound follows. Integral tapes that reduce modulo two inherit
this statement about their reduced nonzero tapes.

## Proof of the new dimension statement

Write T_p for the old packet and T'_p for the internal contribution of
an arbitrary new shorter tape; r_p=rank(T_p) was certified in A2052.
The shorter tape implies the strict inequality

    Σ_p [r_p−rank(T'_p)] > rank(Σ_p (T_p−T'_p)).       (1)

By directness in every paired envelope each D_p=T_p−T'_p has its
marginals contained in the corresponding marginal of D. The right
inequalities in the displayed theorem are A2108's saturated-mode
obstruction (here keep the original tape, not just a minimal witness).

Assume all three intrinsic dimensions of D are ≤5. Among witnesses
of (1) with these dimension ceilings take one with minimal number of
active (D_p≠0) packets. If an active original singleton can be peeled in
two modes, its T'_p is zero, because within its one-dimensional product
space the only tensors over F₂ are zero and T_p. Restore the original
T_p. The left side of (1) decreases by one; the rank of the residual
sum decreases by at least one by the two-mode substitution/retraction
argument A2113. Each remaining D_q marginal lies in the original
marginal of D and hence the new residual sum still has dimensions ≤5.
This contradicts minimality. Thus every original singleton active in
a minimal witness must be dependent on other active marginals in at
least two modes. This use of peeling **does not** assume a crossing
count bound: it spends exactly the known one-product saving in (1).

Any six active packets, in each mode, require a physical circuit of
3–6 distinct packet IDs among those six (one chosen nonzero line per
packet in a space of dimension ≤5). A2114 exhausts these supports;
A2116 repeats the six-way relation census by sorting instead of
hashed triple accumulation. A2117 independently changes the join
order and reproduces all 25,742 six-overcovers, 1,230 seven-overcovers
and no eight-overcover. The last is a clique test: every six-subset of
an active set must lie in the same six-overcover hypergraph. Thus
there are ≤7 active packets, without limiting rank(D) or m.

For every old singleton that is dependent in a mode, some circuit of
size ≤6 inside the active set contains it: express the singleton in
≤5 independent basis vectors of the other actual marginals and combine
within a packet. Use these conditions as an overcover (no peeling is
required of original non-singletons). If ≤6 of the active packets are
all old singletons, (1) forces rank(D)≤5, excluded by A2113 regardless
of how one elects to decompose D. One/two active sets are rank-tight by
A2052/A2061. Counting every remaining overcover gives the following
true actual old subtotals to certify:

| active packets | total | exact via direct sum | exact certified superset | full flattening | exact local |
|---:|---:|---:|---:|---:|---:|
|3|220|182|38|0|0|
|4|531|477|54|0|0|
|5|1260|1062|108|12|78|
|6|948|594|108|0|246|
|7|213|72|21|0|120|

A2115 proves all **3,172** old subtotals rank tight. Direct-sum checks
use all three actual marginal ranks and the arbitrary-field criterion
in [Buczyński–Postinghel–Rupniewski, Thm. 4.17](https://arxiv.org/pdf/1902.06582)
(rank−concise marginal dimension ≤2 on a recursively certified block).
Certified supersets only use actual A2061 rank certificates. Of 444
new full-scope local leaves, A2118 independently proves 408 directly
without any preliminary pins. A2119 independently reconstructs the
other 36 with opposite-order linear independence tests for the pin
steps and exact tiny residual lower bounds. A2117 regenerates all 3,172
supports from native circuit joins (not copied from A2114).

For these S, (1) would yield a shorter formula for the old T_S by
adding its D (of verified minimal rank in the inequality) to the
unchanged internal T'_p in S; inactive packets make zero contribution
to the left side since D_p=0. This contradicts exact rank of T_S,
proving the dimension claim.

## Scope and next route

The theorem applies to any shortened tape with its actual packet
coloring, not just nearby slot moves, paired kernels, closures, or a
finite time search. It is not a classification of high-dimensional
residuals. To find an integral 152 one can skip every strategy that can
only modify the chart through residuals of marginal dimension ≤5,
regardless of how many products cross. A genuinely new construction
should start in a wider residual or with a different source whose
native envelope is not rigid (e.g. new source across more rectangular
ancestors), rather than counting blindly up the local flip radius.

Local data: `FMM-A2114-six-crossings-circuits-and-supports-result.json`,
`FMM-A2115-six-crossing-actual-subtotals-result.json`,
`FMM-A2117-independent-six-overcover-join-result.json`,
`FMM-A2118-direct-six-local-checks-result.json`, and
`FMM-A2119-six-local-alternate-pins-result.json`.
