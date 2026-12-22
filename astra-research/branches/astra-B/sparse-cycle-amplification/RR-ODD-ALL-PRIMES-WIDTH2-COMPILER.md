# The width-two affine linear compiler for each fixed odd label prime

For each fixed odd prime \(p\ge5\), all sufficiently large
\(Q=p^m\) (all degrees m), the one-coordinate affine incidence
mask at width two has an exact circuit with
\[
  Q^3+O_p(Q^{3-.097/p^2})\quad\text{ordered data-times-data products},
  \qquad O_{p,h}(Q^3(\log Q)^c)\quad\text{total scalar work}.
\]
It holds over every field, and over every unital associative data
ring with p invertible (\(c=1\)) or fixed positive characteristic h
(\(c=\max(1,v_p(h)+1)\)). The same statement, with the stronger
saving .012 for p=3 and .0052 for p=2, is proved separately in the
[ternary](RR-WIDTH2-LINEAR-COMPILER.md) and
[binary](RR-BINARY-WIDTH2-CHART-COMPILER.md) notes.
This is **fixed p**; it does not assert a uniform large-Q threshold
as p tends to infinity, arbitrary mixed-characteristic nonunits,
polynomial width, or a time bound for constructing the fixed
circuit. All three are the exact physical one-shot operator for
their own label field, not tensor powers of a seed.

## 1. Geometric inventory and enough spectral width

Use the audited \(p\ge5\) tower, place supply, product palette
and all odd-symbol packing in
[ordinary divisors](RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md)
§3, but take \(n=\lfloor m/(4p^2)\rfloor\) places and d the
largest even integer \(\le .39n\). This only decreases
degree budgets and retains the source inequality \(g\le
(p+.1)n/p^2\) by choosing the same rule for the first genus
\(g\ge n/p^2\). Thus the RR fibres, surjectivity and product
palette (\(3c<m-\Omega_p(m)\)) all still apply. The quotient
dimension \(G=2pn\) gives \(\theta=1/(2p)\). With the
existing odd symmetric intercept every relative reanchoring
identity and both vertex stabilizers are exactly those in
the ternary note, since only \(1/2\) in the *label* field
was used. In particular (4) there holds unchanged.

There are exactly \(Q^3\) private tape products and
\(Q^3/p^d\) shared products. The per-bank relative price
is at most a constant times
\[
    (p^d-1)((1+(p-1)/p^2)/p)^n .
\]
This is the original packed-role expectation without the
polynomial-width charge \(w^2\sim p^d\): here the two
width-two anchored gates are the only channels. Each
nonzero code symbol cancels its own two-dimensional role;
its offset is a fixed palette element times \(\lambda^2/2\).
Averaging and conditional expectation choose the same
injective code as in the paired-role proof. Since
\(-\log_p((1+(p-1)/p^2)/p)>.9\) for \(p\ge5\) (at p=5
check \((29/25)^{10}<5\), and the ratio
\(\log(1+(p-1)/p^2)/\log p\) decreases), the bank saving
exceeds \((.9-.39)/(4p^2)=.1275/p^2\).
Sharing saves \(.39/(4p^2)=.0975/p^2\).
Round to the displayed .097/p². For the asymmetric
linear matrix calls keep the stronger bank bound .1275/p².
Then the block outer exponents are \(\theta,2\), the width
exponent is at most \(\theta-.1275/p^2\), and
\[
                \frac{\theta^2}{2+\theta}<\frac{.125}{p^2}.
\]
Thus there is a uniform strict spectral gap at each fixed p.
The sum of all matching pregates costs \(O(Q^3)\) by literal
k-point sums across \(Q^3/k\) matches.

## 2. Linear correction for p invertible or primary

For p invertible adjoin the central cyclotomic basis
\(R[z]/(1+z+\cdots+z^{p-1})\), free of constant rank p−1.
Forward orthogonality comes from \(z^p=1\) and permutation
of the exponents by each nonzero character digit, and
inversion divides only by p at each stage. The radix-p
transforms and the fixed-by-data thin spectral matrices
therefore give \(O_p(Q^3\log Q)\) work, requiring no new
ordered data products and no copy of the input tape in the
extension.

For the \(p^b\)-primary component put \(x_i=g_i-1\).
Then
\[
              x_i^p=-\sum_{j=1}^{p-1}\binom pj x_i^j .
\]
Each degree in a product is at most \(2p-2\). An overflow
coordinate contributes a factor p after full reduction,
because \(x_i^{p+r}=x_i^r x_i^p\) and reduction uses no
divisions. So only sets J with \(|J|<b\) are necessary.
For each such J, enumerate its fixed ordered overflow
degree pairs, at most \((p^2)^{|J|}\). The slices off J
use truncated multiplication in degrees \(0,\ldots,p-1\)
per variable. The labelled-multiset ranked zeta from the
[ternary primary theorem](RR-WIDTH2-PRIMARY-CONVOLUTION.md)
works on this larger grid unchanged: the last coordinate
factorials \(0!,\ldots,(p-1)!\) are units, its union
test becomes disjointness at the target rank, and the
binomial factor times the input factorials equals \(u!\).
At each grid point and rank pair, multiply the same
fixed-by-data thin matrices. The cost is
\(O_{p,b}(Q^3(\log Q)^{b+1})\) by \(O_{p,b}(D^{b-1})\)
overflow slices and \(O_{p,b}(D^2)\) rank pairs, with
\(D=O(\log Q)\). CRT on the already computed bank keeps the
tape's ordered products single-counted for composite h.

Replay the generalized primary branch:
`python3 replay_rr_odd_primary_group_algebra.py` matches
1,410 fixed-by-data output coefficients over 5, 25, 125,
49 and 1331; the ordinary odd-label routing itself is
already verified in the ternary replay and is an exact
symbolic identity for every odd p.

The publicly available dense asymmetric compiler is
used for fixed linear filters, not on all physical
outputs. Existing dense/vector-intercept/selected-entry
comparisons are unchanged from the width-two notes:
this is a width-two polynomial *excess* improvement with
near-output arithmetic on a literal C4-free mask, not a new
dense FMM exponent. No priority claim beyond the cited
matched comparisons.
