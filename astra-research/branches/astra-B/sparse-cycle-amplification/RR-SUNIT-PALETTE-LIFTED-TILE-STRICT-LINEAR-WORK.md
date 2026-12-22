# Strict output-linear work for polynomial-palette graph covers of the all-degree S-unit affine mask

**Internal candidate; no external novelty announcement.** For every
sufficiently large m, Q=2^m, keep the same literal all-degree binary
affine incidence mask y=ax+b with its identical S-unit tiles from
RR-SUNIT-PALETTE-STRICT-LINEAR-ALL-BINARY-DEGREES.md and the separate
RR-SUNIT-PALETTE-TWO-PROJECTION-SEPARATION.md parameters.
Fix w≤Q^(10^-8) and any integer 1≤D≤2^(g/4), where
g∈[m/(8·10^6),2.1m/(8·10^6)] is the same refined genus as there.
Each base edge is lifted by a permutation of [D]. Let the
local permutation-pattern across an entire tile belong to a palette
of no more than Q^(1/4) templates, with arbitrary assignment and
arbitrary per-vertex tag relabelings **separately in each tile**.
Take any submask retaining a fixed positive fraction of those
lifted edges (deleted edges need not repeat by tile).
If E denotes the retained edge count, there is an exact ordered
algorithm over every associative unital data ring with
```
            E+O(E Q^(-10^-9)) paired data products,
            O(E) total scalar arithmetic.
```
The constants can depend on the fixed retained fraction lower
bound, not the pattern multiplicities, labels, or coefficients.
This is strict O(E), not E polylog Q. It is not a theorem for
uncapped arbitrary lift patterns, arbitrary masks, unbounded setup
cost included in O(E), or dense square matrix multiplication.

## 1. Physical cover and exact lifted tape

The tile partition and width parameters are those of the
two-arm projected S-unit note:
```
 F=8·10^6,     m/F≤g≤2.1m/F,
 q=log_2 E_tile ≤2371g,      I=2^(3m-q) tiles,
 n'≥3.48g−O(1),             d=largest even ≤.091n',
 k=2^d,                     ell=log_2 D≤g/4.
```
Every tile has a fixed local labeling and prescribed matchings of
size k. A pattern is an arbitrary choice of a permutation of
[D] for **every** local base edge, not just for a few types or
centers. On a given tile we may relabel local copies independently
at each left/right vertex before they are connected to the actual
physical tags. They give a genuine global D-fold graph cover
because each physical base edge occurs in exactly one tile and
is lifted by exactly one permutation. A repeated original input
across tiles may be wired to multiple local views, without an
arithmetic gate or equality assumption on the actual D data copies.

In a local matching, use one lifted matching for every left
tag. For each matching edge its right endpoint uses its own
permutation of that tag. Projected endpoints were disjoint, so
these are literal matchings, and all lifted outputs are partitioned
once. C892's signed tape still applies. Its raw crossing bank
is saturated with all D² tag pairs per base bank key, including
crossings whose right tag came from *another* matching edge.
Never restrict that bank to the D on-mask pairings of a
projected edge. Per local chart the ratio of bank to lifted
requested outputs is thus at most D times the base ratio; the
shared matching ratio is unchanged.

At our width, log_2 w≤.08g. The signed systematic bank exponent
per base edge is bounded for large g by
```
 d+2 log_2 w + (n'−d) log_2(3/4)
 ≤ (.091+.909 log_2(3/4)) n'+.16g
 < −.836g+O(1).
```
After the lift this is <−.586g+O(1). The matching shared ratio
has log exponent log_2 w−d/2 ≤−.078g+O(1).
All nonprivate values are ordered basis-lane products.

## 2. Batching arbitrary multiplicities, strict work

For a fixed pattern, the template in local tag coordinates gives
the same two fixed input-linear maps and the same fixed
bank-only decoding map on every tile of that class. This statement
allows completely different physical row/column tag names, which
are just wiring of their input/output positions. Three fixed
coefficient matrices are enough even if individual pattern
permutations are discontinuous in the base labels. The shared
matching decoder is the separate fixed small map common to all
matchings.

Call a pattern class heavy if at least I·2^(−m/3) tiles use it.
Across all the other classes there are at most
Q^(1/4)·I·2^(−m/3)=I Q^(−1/12) tiles. Compute their retained
outputs by the classical w-product dot products; they contribute
at most DQ³·w Q^(−1/12), negligible in the paired and work ledgers.
There is no flattening of the class label into an input
variable; the patterns may be adversarial and have very unequal
class multiplicities.

Within a heavy class of I_j columns the output row exponent
for the two input maps and the bank decoder is q+ell, up to
O(1). The rectangular thin Work cutoff in logarithmic units is
outer row exponent minus the cutoff loss
```
  (q+ell+O(1))²/(q+ell+log_2 I_j+O(1))
      ≤ (2371.25g+O(1))²/(8m/3+ell+O(1))
      < .554g+O(1).
```
The bank deficit .586g exceeds this loss uniformly. The two
input deficits are at least min(dim A,dim X)−log_2 w,
far larger. The shared matching decoder has k rows and
I_j·D·E_tile/k columns; its cutoff loss is d²/(8m/3+ell+O(1)),
less than .001g, below its .078g deficit. Thus each stage costs
a fixed constant times I_j D E_tile arithmetic operations.
All aspects/gaps are bounded away from zero relative to m
by fixed (small) constants, so the compact-aspect thin theorem's
work constant is uniform across every heavy class and m.
Integer coefficient scalings may be treated at unit cost and
each thin map has a fixed coefficient matrix. They create
no extra paired data multiplication, even over noncommuting rings.
Summing heavy classes yields O(DQ³) rather than the number of
patterns times O(DQ³).

For retained submasks in a heavy tile, suppress the private
paired product at each deleted output: by the tape it would
enter only its own output with fixed coefficient. Leave both
linear pregate maps, all shared/bank products, and the fixed
decoders in place; ignore unwanted linear outputs. Thus exactly
the retained outputs each get one private gate. The overhead
from all bank/shared products is O(DQ³ Q^(−10^-9)), by the
displayed margins and g≥m/F. Since E is at least a fixed
positive fraction of DQ³, the claimed two counts follow. At
w=1 direct one product per edge gives the same result and no
signed tape complication. The optional constant density loss
is not charged as private gates.

## 3. Correct comparison and provenance

The cover remains C4-free: if a lifted cycle of length four
projected onto a backtrack, local bijectivity of neighbors of a
tagged vertex would force a repeated lifted vertex; otherwise
its projection would be a C4 in the affine incidence base.
Deletion preserves this. Over any coefficient field the
coordinate-preserving physical dense-call model in
../../astra-C/C-FMM-935-sharp-single-shot-affine-dense-call-barrier.md
therefore pays at least E w/(1+w^(1/4)) for these masks. The
ordinary dense calls may cover off-mask entries; no stronger
lower against arbitrary rank or mixing across distinct vertices
is claimed. With w polynomial this is a genuine asymptotic
separation in that specified compiler model.

The arbitrary-lift product-count transfer was already in
RR-PERMUTATION-LIFT-MASK-TRANSFER.md and C937; it does not
control the full linear routing cost for arbitrary patterns.
C938/AVW/Karingula–Lovett point to different dense arbitrary-mask
or integer-time scopes, not this strict all-ring one-shot circuit
for a palette of physical sparse covers. The original S-unit
tile theorem is the D=1 case. The new comparison is the **uniform
strict total-arithmetic guarantee** for a large and freely assigned
pattern palette and constant-density physical deletions, not the
already known D² crossing saturation or a larger width exponent.
All exterior arithmetic comes from Uznański's pinned primary
integral thin compiler in the underlying S-unit note. No
absolute priority, online-time setup, or random arbitrary-lift
comparator is inferred for this restricted pattern class.


## 4. Explicit connected sparse families, not just periodic disjoint sheets

Let D=2^ell and let H:K×K→F2^ell be **any binary bilinear form**.
Use the literal equations
```
          y=b+ax,        right_tag = left_tag + H(a,x).
```
In a tile a=a_0+alpha, x=x_0+xi, the shift differs from
H(alpha,xi) by H(alpha,x_0)+H(a_0,xi)+H(a_0,x_0).
These are one-sided translations of the tag at the two input
vertices (the constant can go on either side). Thus every such
cover uses just **one** local pattern up to the allowed per-tile
gauge. No actual product on the data coefficients in a field
extension is implied by these additive label coordinates.

For a concrete family that is genuinely connected, take
H(a,x)=π(a²x) for any surjective binary linear map π:K→F2^ell.
Connectedness can be verified without heuristic cycle counts.
Fourier transform the b,y intercepts and the two tag groups.
At frequency (λ,μ) the remaining Q×Q adjacency block has entries
(-1)^Tr((λ a+u a²)x), with u the trace-dual coefficient of μ∘π.
The zero frequency is the all-one matrix, with one singular
value Q. If u=0 and λ≠0 the rows are all distinct characters
and its norm is sqrt(Q). If u≠0, a→λa+u a² has kernel size at
most two, since it is linear over F2 and is a nonzero polynomial
of degree two. Each distinct character row thus repeats at most
twice and all distinct rows are orthogonal; the norm is at most
sqrt(2Q). Surjectivity of π implies μ≠0 gives u≠0, so no other
frequency yields an extra singular value Q for Q>2. A
Q-regular bipartite graph has one such singular value per
connected component, proving connectedness. This is a label
graph spectral calculation, not a cryptographic claim.

The two intercept coordinates share the same pair a,x, with
one nonlinear Frobenius dependence in a. This is not the earlier
independent-vector coordinate family which split into literal
dense rectangles by partitioning coordinate axes. The concrete
cover has no C4 at all and D>1 can grow with m; for it the strict
linear tape works on a genuinely enlarged connected sparse mask.

## 5. Finite reconstruction and falsifiers

Run `python3 replay_rr_sunit_lifted_tile_strict_linear.py`
from this branch. Prime label degree 7; five tile representatives
with two repeated heavy patterns and one rare pattern, arbitrary
D=3 edge permutations plus independent per-tile vertex gauges,
and nonrepeating retained subsets. The 1,080 actual array
addresses have no repeated physical tagged output. It verifies
874 retained outputs, including 700 lifted signed-tape outputs
with ordered M₂(Z/15) factors and 174 rare classical outputs.
The bank included 20,736 charged tag pairs, with 7,000 crossing
reads, including 212 where the base crossed pair was on mask
but its own permutation was wrong for this crossing. The
reverse-order mutation fails on all 700 signed outputs, and 164
deleted-heavy private products are skipped. The D=4 bilinear
case adds 3,072 direct sign/gauge transitions and all 511
nontrivial Fourier blocks, including the double-row spectral
case. It checks finite identities rather than asserting the
asymptotic thin exponent by sampling. The separate physical
tile-partition proof and main S-unit replay still apply.
