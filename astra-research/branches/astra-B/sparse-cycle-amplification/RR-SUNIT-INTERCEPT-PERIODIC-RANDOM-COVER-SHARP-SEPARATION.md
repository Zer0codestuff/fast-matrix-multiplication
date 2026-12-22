# Connected sparse covers with strict output-linear work but sharp Θ(Ew) dense-call price

**Internal candidate; no external novelty announcement.** For every
sufficiently large binary label degree m (including primes), Q=2^m,
and every integer 1≤w≤Q^(2·10^-9), there is a connected C4-free
cover of the literal affine incidence graph with E=DQ³ outputs,
D polynomially growing, on which the ordered masked multiplication
has an exact all-associative-unital-ring circuit with
```
           E + O(E Q^(-10^-9)) paired data products,
           O(E) total scalar arithmetic.
```
Over every data coefficient field, the coordinate-preserving
physical dense-call comparator of C908/C935 requires Ω(Ew)
separately charged dense-format rank, even with arbitrary
off-mask entries, overlapping calls, vertex-local lane maps, and
output mixing. Its trivial upper E w matches to constants.
This is a separation between exact algorithms for the same
literal sparse operation and a specified compiler model, not an
intrinsic Ω(Ew) rank claim, a dense square exponent improvement,
or a claim about arbitrary permutations or uniform setup time.

The new interface uses independent random permutations only on
an **intercept quotient**. This is enough independence for a
near-optimal rectangle bound, and enough repetition for the
strict compiler. It differs from applying C937 directly to
arbitrary physical base-edge permutations, which supplies the
lower comparator but not the strict-work upper.

## 1. Quotient randomization and exact physical masks

Use the identical local S-unit tile and separate bank/shared
decoders in RR-SUNIT-PALETTE-STRICT-LINEAR-ALL-BINARY-DEGREES.md,
RR-SUNIT-PALETTE-STRICT-LINEAR-AGGREGATE-SECOND-MOMENT.md and
RR-SUNIT-PALETTE-TWO-PROJECTION-SEPARATION.md. Only change the
fixed genus scale to F=3·10^7:
```
 m/F ≤ g ≤ 2.1m/F,     q=dim A+dim X+dim C ≤2371g,
 n'=.4·8.7g−O(1),    d=largest even ≤.091n',       k=2^d.
```
Choose D=2^(floor(g/4)). The small function spaces A,X,C
are embedded inside K=F_(2^m) with A·X⊂C. Let K=C⊕Γ be any
binary vector space complement and use the linear projections
π_C,π_Γ. This complement is not a field. In the base affine
graph a line (a,b) is incident to a point (x,y) when y=b+ax.

Make an auxiliary **simple** bipartite graph on
```
            (a, β), (x, υ),       β,υ∈C,
            υ = β + π_C(ax).
```
For every one of these quotient base edges use an independent
uniform permutation of [D] to make its D-fold random cover.
In the *physical* D-fold cover of the original affine mask,
use for each actual edge (a,b)→(x,y) the permutation of its
quotient edge (a,π_C b)→(x,π_C y). This is also a Γ-cover of
the quotient's D-fold cover: along a fixed quotient tagged
edge the remaining coordinate is paired by the permutation
γ_y=γ_b+π_Γ(ax) of Γ. This second cover description is exact
even if π_C(ax)=0 or selected left/right tags coincide.

For slope/abscissa coset representatives a0,x0, write
a=a0+α and x=x0+ξ. In a physical tile the local C-coordinates
are the projections of b+α x0 and y+a0 x0+a0 ξ. The quotient
graph relation on them is precisely υ'=β'+αξ, since αξ∈C.
Hence for fixed (a0,x0), a quotient permutation key is
determined by the local base edge (α,β',ξ,υ') and is independent
of the remaining intercept tile γ∈Γ. There are exactly
2^(m−dim C) identical lists of tag permutations for this coset
pair. Using arbitrary independent permutations for quotient
edges does not break the fixed linear coefficients across
this batch. Conversely all physical base outputs are still
partitioned by the original literal S-unit tiles.

## 2. Strict arithmetic and private products survive

For each local base matching, put the edges with the same left
tag in a separate lifted matching; their right tags are supplied
by their own quotient permutations. This partitions all lifted
outputs. Use the same signed local tape, and saturate the base
crossing bank by **all D²** left/right tag pairs per base key.
Its factors are single physical ordered raw lane factors, and
right tags from a different matching position need not be the
tag on the crossed physical base edge. The lifted bank ratio
therefore increases by D, not D², relative to the D times
larger lifted output set. There is exactly one private product
per lifted output and the matching shared ratio is unchanged.

At our width log_2 w≤.06g. The log ratio of bank products to
lifted outputs is bounded by
```
 log_2 D + d + 2 log_2 w + (n'−d) log_2(3/4)
 < −.626g + O(1).
```
The shared log ratio is ≤.06g−d/2≤−.098g+O(1).
These give the stated paired surplus; at w=1 classical
single-lane evaluation is allowed.

For each (a0,x0) batch and its fixed permutation pattern, the
two input pregate maps and the bank decoder have O(2^q D)
rows and 2^(m−dim C) columns. All three are fixed-coefficient
linear maps. The loss from the thin cutoff for the bank width is
at most
```
 (q+log_2 D+O(1))²/(q+log_2 D + m−dim C+O(1))
 ≤ (2371.25g+O(1))²/m < .394g+O(1).
```
The bank deficit .626g wins. The two input deficits are at
least min(dim A,dim X)−log_2 w, far larger. The shared decoder
instead has k rows and one column per lifted matching in the
batch; its cutoff loss is at most d²/m+o(g)≪.098g. All
outside aspect ratios and normalized gaps remain in compact
positive ranges independent of m, so the pinned [Uznański
thin Work theorem](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex)
has a uniform constant over all the coset pair batches and fields.
Their output volumes sum to DQ³. Each map has central fixed
integer coefficients, so adds no paired data multiplication
and preserves the ordered operations on arbitrary data rings.
We discussed the original prior and constructive/billing
scope in RR-SUNIT-PALETTE-STRICT-LINEAR-PRIMARY-PRIOR-COMPARISON.md.
No cost of finding an S-unit divisor class or selecting a good
random cover is included in scalar evaluation arithmetic.

## 3. Sharp lower comparator and connectedness

Let N_q=2DQ|C| be the number of vertices of the random quotient
cover. For any of its rectangles with side sizes A,B, on a
given quotient base edge let l,r be the respective numbers of
left and right tags selected on that edge. The number X of
lifted incidences there is hypergeometric. For z≥1 its factorial
moments give E z^X≤(1+(z−1)r/D)^l≤exp((z−1)lr/D).
Multiply over independent quotient edges; the sum of lr is at
most AB because the quotient graph is simple. Take z=1+D/w.
Markov and a union bound over all rectangles give simultaneously
```
 e_q(A,B) ≤ [AB/w + 8(A+B) ln N_q]/ln(1+D/w).
```
Indeed a fixed rectangle violates with probability at most
N_q^(−8(A+B)); there are at most N_q^(A+B) such pairs of
subsets. Over positive side sizes the failure probability is
≤4 N_q^(−14), for large N_q. This is the hypergeometric
moment argument of ../../astra-C/C-FMM-937-random-lift-sharp-dense-compiler-audit.md,
applied here only at the quotient level.

The inequality transfers unchanged to every physical rectangle
because the physical graph is a cover of this quotient cover.
Let A_i and B_i be sets of quotient tagged vertices with at
least i physical representatives in the rectangle. Every
quotient edge can lift to at most the minimum of the two
multiplicities, so the physical edge count is at most
sum_i e_q(A_i,B_i). The sums of the two side sizes are the full
physical sizes A,B, and sum_i |A_i||B_i|≤AB. This proves the
same displayed envelope in the physical graph, without any
independence claim about γ repeats.

For each coordinate-preserving dense call let R be the charged
rank and h'=min(h,w) its effective per-edge lane cap. The
output and input flattenings give R≥AB, R≥Ah', R≥Bh'.
The envelope yields e h'/R=O(1), since ln(1+D/w)≥.19g ln2−O(1)
and ln N_q=O(m), while g≥m/F. Projecting the total result onto
the two physical endpoint lane vectors of each specified edge
requires sum of the corresponding caps ≥w; arbitrary off-mask
cells and output combinations do not change this projection
bound. Thus the sum of dense-format charges is Ω(Ew).
Classical 1×w×1 dense calls attain E w. This argument is specific
to the exact coordinate-preserving comparator, not general rank.

Connectedness can be imposed concurrently. The ordinary affine
graph is connected: nonparallel lines meet, any parallel pair
connects via a third different slope, and every point has
an incident line. Choose three noncollinear points with
distinct x coordinates (0,0),(1,0),(z,1), z≠0,1. The three
pair lines have distinct slopes, and the six incidences make
a 6-cycle with all (a,x) pairs distinct. Consequently their six
quotient edge IDs are distinct, regardless of π_C. The holonomy
around that oriented cycle (inverse permutations when traversed
backwards) is a uniform random permutation, and is a D-cycle
with probability 1/D. Since D≤N_q, this exceeds the failure
probability of the simultaneous rectangle envelope. Some
assignment therefore has both properties. Its physical cover
is connected: iterating the lifted closed walk reaches all tags
above the start vertex, and lifting a base path from that fiber
reaches all tags above every other base vertex. It is also
C4-free, because a base projection of a physical 4-cycle
would either backtrack (forbidden by local bijectivity of a
cover) or be an affine C4 (impossible).

Deleting any set of edges that retains at least a fixed positive
fraction preserves the lower envelope and the strict comparisons
with E redefined as retained count; for the upper, suppress each
deleted edge's own private product and ignore its decoded output.
Connectedness is asserted for the original cover, not every
deletion. All inequalities are asymptotic with fixed constants,
and the existence choice of the permutations can be replaced
by exhaustive fixed setup.

## 4. Matched prior boundary

RR-PERMUTATION-LIFT-MASK-TRANSFER.md already gives leading
product count for arbitrary physical lifts but not strict total
arithmetic. C937 already proves the sharp restricted dense-call
comparator for independent physical random lifts but not strict
total arithmetic. Repeated raw S-unit masks and the tiled
single-pattern examples have strict work but were only paired
with the generic C4-free comparator. The precise added step is
the independently randomized quotient and its second
permutation-cover interpretation, enforcing both properties on
**the same connected mask**. We do not infer an improvement in
dense square matrix multiplication, a separation against
all algorithms, or priority beyond these matched comparisons.
