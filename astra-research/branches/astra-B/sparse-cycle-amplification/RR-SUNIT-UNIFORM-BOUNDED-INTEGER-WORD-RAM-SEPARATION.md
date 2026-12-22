# Uniform bounded-integer output-linear time, including setup, for the connected sheet families

**Internal candidate, narrower exponent and numerical domain.** For
every sufficiently large binary label degree m and intercept scale s
with u=min(m,s)→∞, the connected regular masks of
RR-SUNIT-ARBITRARY-SHEET-LIFT-ALL-DENSITY-SEPARATION.md have a
uniform word algorithm including mask/circuit preparation:
\[
 N=2^{m+s}\text{ per side},\quad E=2^{2m+s},\quad
 w\le 2^{2\cdot10^{-14}u}.
\]
Sample a mask in expected O(E) Word RAM time. For signed integer
inputs of magnitude at most \(N^{C_*}\), with fixed \(C_*\),
compute all specified exact outputs in O(E) deterministic word
operations given the sampled template. The same setup exposes the
all-ring arithmetic circuit with \(E+O(E2^{-10^{-15}u})\)
paired data products. Correctness and connectedness hold on every
successful sample; with high probability the separately charged
coordinate-preserving dense-call price is
\(\Omega(E\max\{1,wu/m\})\), hence \(\Theta(Ew)\) at each fixed
density exponent \(\sigma\in(1,2)\). The graph here is produced
by a randomized mask constructor, not a deterministic listing of
all witness masks. No time for checking all rectangles is hidden
in the setup. The claimed word time is not for unbounded ring
encodings, and no global square exponent claim follows.

## 1. Original rather than refined tower: leave plenty of budget

Use the original \(\mathbb F_2\) García–Stichtenoth tower steps
with \(r_0=2^{16}\) (constant), **not** invariant-flag descents.
Take the first original genus \(g\ge u/F_0\) with \(F_0=2\cdot10^{12}\).
The genus jumps are eventually at most \(2r_0\), by the same
split-place ratio and genus bound for the original levels in the
base S-unit note; thus \(g/u\le 2r_0/F_0=6.5536\cdot10^{-8}\).
All degree-32 supply bounds there hold on this subsequence.
The two-projection S-unit choices of \(N_{\rm pool}=\lceil20g\rceil\)
(round to even), \(R\sim1980g\), \(n=\lfloor8.7g\rfloor\) and
\(n'=\lfloor.4n\rfloor\) are unchanged up to O(1).
The \(K=\mathbb F_{2^m}\) degree-m evaluation still has vastly more
degree than the pole envelopes (\(q\le2371g\)). Use the same
\(d\le.091n'\) even, \(\ell=\lfloor g/4\rfloor\), \(D=2^\ell\),
and sheet batch sizes with the outer exponent u from the general
sheet theorem. Now \(\log_2 w\le .04g\); the lifted bank deficit is
\[
 -[(.091+.909\log_2(3/4))\,3.48 + .08 + .25]g
 \ > .666g+O(1).
\]
The shared deficit is at least .118g+O(1); loss in the bank thin
cutoff is at most \((2371.25g)^2/u<.369g\).
The numerator margins are conservative, not limiting case
equalities; fixed shape constants remain uniform at scale u.

## 2. Supply explicit representations instead of charging an RR oracle

Write \(t=x_1\). At original tower level j=O(log u), the
extension degree e over \(\mathbb F_2(t)\) is a power of the
fixed r0 and is polynomial in u. Maintain the triangular
monomial basis of the successive extensions. We only need
arithmetic and coefficient bounds \(2^{O((\log u)^2)}\), not
a sharp polynomial in u. To justify these bounds directly:
at each step, the new right side \(x_i^{r_0}/(x_i^{r_0-1}+1)\)
uses a constant number of old-base products and one inverse.
That inverse is a rational linear solve of order at most e.
Clearing a common denominator and using fraction-free
elimination multiplies the rational coefficient degree bounds
by \(e^{O(1)}\). For a product of two basis monomials in the new
variable of exponents below r0, their exponents total at most
\(2r_0-2\). The one defining relation reduces them below r0
with at most one copy of the right side. Hence building the
whole new multiplication table uses polynomially many old
operations, each coefficient degree at most \(e^{O(1)}\) times
the old bound. This iterates over O(log u) levels.

Find a separating primitive element by trying
\(\alpha_c=\sum_{i=2}^{j}c^i x_i\) for distinct low-degree
\(c\in\mathbb F_2[t]\). Each pair of separable embeddings
disagrees on some generator, so at most j·e² values can cause
an embedding collision. Test e-dimensionality of the powers
by rational linear algebra. For coefficient control, give the
fixed multiplication matrix of \(\alpha_c\) a single common
denominator \(\Delta\); its k-th power has denominator \(\Delta^k\)
and numerator matrix degree growing only linearly in k.
The resulting minimal-polynomial degrees are within the
\(2^{O((\log u)^2)}\) bound. Scale \(\alpha_c\) by a common
polynomial denominator of its minimal-polynomial coefficients
to obtain an integral primitive equation over \(\mathbb F_2[t]\).
Do the same independently after changing \(t\) to \(1/t\).
[ Poteaux–Weimann, Fast Integral Bases Computation, Corollary 1 ](https://weimann.users.lmno.cnrs.fr/integral_bases.pdf)
computes both maximal-order bases in polynomial time in degree
and discriminant height, including characteristic at most e.
Their small-characteristic bound has the quadratic index term;
we do not use their large-characteristic soft-linear bound.

All chosen finite places are on the smooth open where the tower
denominators are nonzero. The defining equations are triangular
with derivative 1 in the newly introduced variable; hence on
each such branch the base parameter t gives an étale coordinate.
To evaluate a rational basis element at a finite place, expand
in t−t(P) in the residue field and lift the triangular equations
to denominator order plus one. The order of a base polynomial
denominator is bounded by its degree; cancellation is then
ordinary finite arithmetic. We obtain the finite prime ideal
as the kernel of residue evaluation of the integral basis
modulo the base-place polynomial, also including its multiples
of the basis. This is ordinary finite-field elimination and
polynomial module/Hermite computations. At unique infinity
use \(1/x_j\) as uniformizer; total ramification and the
simple-pole induction give order one there. In the maximal
order localized above \(1/t=0\) the needed infinite ideals are
therefore directly powers of this principal local ideal.
Multiplying the finite ideal lists (or their inverses) gives
the finite fractional divisor ideals, with divisor heights
O(g); the generator/evaluation heights above are still
\(2^{O((\log u)^2)}\). Now [Hess's effective
Riemann–Roch algorithm](https://doi.org/10.1006/jsco.2001.0513)
(and explicit Algorithm 2.7/Remark 2.8 of his [dissertation](https://www.kantmath.de/publications/diss/hess.pdf))
takes polynomial time in these sizes. This includes obtaining
the genus if desired from a sufficiently large known multiple
of \(P_\infty\), using \(\ell(D)=\deg D+1-g\) once
\(\deg D>2g-2\). There is no computation of the whole class
group in the algorithm.

Enumerate degree-32 roles by their split tower values in the
fixed extension and their Frobenius orbits. For a degree-m
evaluation place, scan t in \(\mathbb F_{2^m}\), limiting to t
of full degree m, and solve each successive additive equation
by a precomputed binary linear solver plus enumerating at
most r0 roots. The number of branches per first value is at
most e. Existence also with full-degree t follows from
Hasse–Weil: the points above the union of proper residue
subfields of t number at most \(e\,m\,2^{m/2}\), and the
excluded poles/nonétale chart points are polynomial in e and
j. For the latter, each \(x_i\) map has degree at most e by
forward/backward tower equations, so the finitely many
forbidden values per stage have total O(j r0 e) points.
The search costs \(Q^{1+o(1)}\), even using basic polynomial
arithmetic; an irreducible polynomial for the presented
\(\mathbb F_{2^m}\) can also be found by a scan of at most
\(2^m\) candidates with polynomial-time Frobenius tests.

## 3. Count every geometry search against output size

The largest class of half-pool sums can be found by comparing
all pairs (whether \(\ell(D_1-D_2)>0\) at degree zero), using
at most \(2^{40g+O(1)}\) RR calls and extracting each principal
ratio directly from its nonzero Riemann–Roch vector. This is
exhaustive equivalence for a prescribed finite divisor list,
not a new class group algorithm. Enumerate role subsets
(\(\le2^{1980g+O(1)}\)) and both 32-bit projection functionals
at each of n roles (\(2^{64n}\)). Enumerate valid projected
types and try all candidate shattered role subsets. Counting
the ratio list, type tests, shattering check, and brute
systematic code search still gives \(Q^{o(1)}2^{K_0 g}\)
with a small fixed \(K_0\) (e.g. 3000): for the code,
there is no need to brute-force all \(d(n'-d)\) column bits.
Use conditional expectation for the signed weight enumerator
after each parity column. Its conditional expected
\(\sum_{\delta\ne0}2^{-\mathrm{wt}(\text{unsystematic columns}
 \cdot\delta)}\) multiplies the current sum by \((3/4)\)
per unassigned column. Evaluate the two choices of each
new bit (or all \(2^d\) choices of the next column) by
enumerating all \(\delta\), and keep a non-increasing conditional
expectation. Thus code search is \(2^{O(d)}\operatorname{poly}(g)\).
With our genus budget even \(3000g <0.001u\) for large u.
Evaluation of all bases, residue sections and steering ratios
fits these same bounds. The degree-m place scan dominates the
geometry term \(Q^{1+o(1)}=o(E)\).

## 4. Uniform circuit generation, random cover, and word accounting

Write the random quotient permutation table explicitly. There
are \(Q^2|C|\) quotient edges; unbiased shuffles cost only
\(O(Q^2|C|D)\) expected word operations. To ensure the fixed
6-cycle monodromy is a D-cycle, sample the five other
permutations and an independent uniform D-cycle (make a random
ordering of the D tags), and solve for the last permutation.
This samples **exactly** the independent-permutation law
conditioned on that event, which has probability 1/D. The
rectangle failure probability under this sampler is at most
\(4D N_q^{-14}\). Neither sampling nor the arithmetic
algorithm tests the rectangle property. Connectedness is
always guaranteed by the real 6-cycle and the explicit
sheet shift. The work bound and output correctness do not
depend on the rectangle property.

For each (slope coset, abscissa coset) pair, enumerate the
lifted local tape, the all-tag bank and their fixed matrices.
Templates are indexed by local binary spaces of log sizes
O(g), plus tag indices. Expanding one private/shared factor
costs at most k·w entries; expanding a bank correction at
worst (k·w)^2 per output, with grouping/indexing polynomial
in the local log lengths. Even explicitly considering D²
tag options while building a template costs only
\(2^{O(g)}\) times its output row count, with a small absolute
constant (10 suffices), far below the batch column length
\(2^{b_0}\) where \(b_0=u-d_C-\ell\). Dense zero
initialization of each fixed coefficient matrix costs at
most its batch output size, since the width is smaller
than the other outer side. Compile the three work shapes
and the small shared decoder by [Uznański's pinned
constructive integer circuit and Word RAM appendix](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex):
generate at a sufficiently smaller fixed tensor-root scale
(bounds polynomial in the small area) and tensor/batch the
result, preserving exact identities and O of the output area
including generation. All aspect/gap constants are fixed by
F0 and r0. Matrices with one fixed coefficient operand may
just run the same program; their gates are linear in the
data and introduce no paired data products. Repeat at most
O(E) work over the actual batches, with every virtual input
and output address computed by the literal tile and fixed
Γ shifts.

For the label computations, finite-field multiplication and
binary linear projections on m-bit field coordinates can be
implemented in O(1) word operations after making small tables:
break a coordinate into a fixed number of chunks of size at
most m/8, tabulate products of chunk pairs at every positional
shift and projections of individual chunks, and XOR their
constant number of answers. This costs \(Q^{1/4+o(1)}\) setup,
so forming the quotient permutation keys, coset maps and local
wire addresses has constant cost per indexed entry, not an
extra \(\operatorname{poly}(m)\) factor per output. Physical
addressing (including very large artificial sheet indices)
fits fixed numbers of words of length \(\Theta(m+s)\).

For signed integer data of magnitude at most \(N^{C_*}\),
run over \(\mathbb Z/2^v\) with \(2^v>2wN^{2C_*}\),
and return centered residues. The integer circuit is correct
over this ring; there is no randomized numerical approximation.
The modulus and values fit O(1) words, so also input/outputs,
integer shifts, reductions and index offsets cost O(E).
There are at most \(2Nw \le O(E)\) input entries.
This is evaluation plus finite uniform setup in O(E) word time
(expected only for unbiased mask sampling), not just an
existential central-coefficient circuit or a promise to amortize
an undisclosed huge preprocessing by adding sheets.
