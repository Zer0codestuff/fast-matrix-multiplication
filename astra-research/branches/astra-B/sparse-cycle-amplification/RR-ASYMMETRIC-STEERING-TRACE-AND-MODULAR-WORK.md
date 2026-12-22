# Complete trace-tape linear routing on all-degree affine masks

**Candidate, separate from the signed all-ring theorem.** Let
\(Q=p^m\) with \(p=2,3\) the **label** prime, all sufficiently large m.
For the literal affine mask \(y=ax+b\) take fixed
\[
 w\le Q^{1/23000}\quad(p=2),\qquad
 w\le Q^{1/30000}\quad(p=3).
\]
Over every associative unital data ring of any **fixed positive**
characteristic, the exact ordered product count is
\(Q^3+O(Q^{3-\eta})\) for some fixed \(\eta>0\);
**all** linear work is \(O(Q^3\operatorname{polylog}Q)\).
The exponent/constant of the polylog and the surplus may depend on
the fixed characteristic. There is also a bounded integer result:
on inputs \(\le Q^C\) in absolute value, the same widths use
\(Q^3[1+\exp(-\Omega_C(\log Q/\log\log Q))]\) modular products
in one word-size modulus \(Q^{O_C(1)}\), total
\(O_C(Q^3\operatorname{polylog}Q)\) modular arithmetic/linear work,
with exact signed recovery. This is evaluating precomputed circuits,
not a bound on finding their constants, not characteristic-zero
bilinear rank, and not hardware. The separate signed chart theorem
has a smaller width but works over arbitrary rings.

## 1. Product and bank exponents on the small-right-steer chart

Choose exactly the curve, role, asymmetric steering and common
right-shift chart of
[RR asymmetric steering §§1–4](RR-ASYMMETRIC-STEERING-ALL-DEGREE-COMPILER.md);
its RR parameters are \(F=4000\) (binary) or \(30000\) (ternary).
Instead of the signed lane code, select the largest even \(d\le .26n\)
and use the systematic code, relative trace bank and class partitions
of [the positive-data note](RR-ORDINARY-DIVISORS-POSITIVE-DATA-AND-MODULAR.md).
Let \(k=p^d\), and choose an allowed auxiliary field size q
at least \(2k\) within constant factor (fixed data prime powers) or
polylog factor (data primes \(\le O_C(\log Q)\)).
Use \(O(\log\log Q)\) classes, the same fixed label maps within
every physical matching. The exponent orbit capacity \(w\le q^{.94}\)
holds with room: \(.94d/m\) tends to .000045214 (binary) or .00003503066
(ternary). Always use enough fixed limb blocks so .94 is below
the allowed width; the field-degree restrictions also avoid trace
normalizations at the data prime. The data field/ring coefficients
are scalar coefficients only; all label geometry is over \(K\).

Each class T of actual position labels uses two helper stages:
evaluation sets \((T\setminus S_0)\cup S_0\) and
\((T\cap S_0)\cup S_1\), where \(S_0,S_1\) are disjoint helper
bases in the same auxiliary extension. A vacant target stage can
be dropped. Thus total non-bank products per matching are
\(k+O(D\log\log Q)\), not \(q\) times the number of classes.
Here D is the monomial shadow dimension of
[C903 prime-power lift](../../astra-C/C-FMM-903-prime-power-trace-lift.md)
for fixed positive data characteristic, or the uniform shadow in
[bounded-integer modular §1–2](RR-COUPLED-BANK-EXACT-BOUNDED-INTEGER-MODULAR.md)
for the growing CRT primes. This is respectively a fixed power
saving or the stated stretched-exponential relative saving.

For the literal physical cross product at relative code z, the
bank key now contains (physical ordered pair, class, auxiliary
**relative** row-to-column label, relative evaluation point).
It depends neither on decoding weights nor on the coset center.
In binary the joint relative/offset weight is 4 per nonzero
systematic index; in ternary the relative weight is ≤3 and the
offset is fixed per relative index and palette product. The
identical coupled enumerators thus price all bank products at
\(O(Q^{3-\eta_B+o(1)})\), where, putting
\((\tau,\lambda)=(\log_2(32/17),\log_2(5/4))\) or
\((\log_3(81/29),\log_3(1+6/27))\),
\[
 \eta_B=[\tau-.26(1+\lambda+\tau)]\,n/m
 \ \longrightarrow\ 
 .00006134159\ldots\quad\text{(binary)},\qquad
 .00005509385\ldots\quad\text{(ternary)} .
\]
The q factor in the bank is already charged as \(p^{d+o(m)}\).
There is no \(w^2\) bank multiplier in this trace version. The
two chart cutoff losses are still .00004819736 and .00004036826,
strictly below these \(\eta_B\)'s; so smaller power slack absorbs
all polylog factors and format rounding.

## 2. Chart the bank to each private **evaluation value**, not to each output

Use the original chart's \(x=x_0+x_1,a=x_0+\alpha,b'=b+a x_0\)
and \(\mathcal H=\ker\pi\times K\), with \(X\) the common small
right-shift space. Anchor every gate row at the **canonical**
position \(v=0\) for the packet, just as for signed shared pregates.
Its template row is \((t,x_c,\text{class},\text{tape},\zeta)\),
where \(x_c\) runs through \(X/(r_tV)\) representatives, and
\(\zeta\) is one of its actual paid auxiliary evaluation points.
The number of these rows is
\[
 |M|\,|X|/k\ \bigl(k+O(D\log\log Q)\bigr)=O(|M||X|).
\]
For each gauge and both legs, the coefficient of a data lane at
position u is the fixed scalar trace coefficient associated to
\(\zeta-i(u)\), or zero if it is not the selected class/stage.
This is just a template coefficient replacing the ±1 used in
the signed pregates. The A shift and B chirp formulas of the
original chart §3 apply verbatim, selecting inner arrays \(|M|w\)
and \(|X|w\) per column and unchanged outer axes. The strict input
thin gaps still hold (width exponent remains far below \(\theta,\xi\)).
All actual private evaluation products are computed once with their
two physical factors in **original** operand order.

For every gate row, its crossing term at \((u,z)\), \(u\ne z\),
is one **ordered** bank value, not expanded over lanes. Use
\((\zeta-i(u),i(z)-i(u))\) with the class to identify its two
literal factors. The exact ordered physical pair is located by
the bank shifts of the signed chart §2, now with \(v=0\).
The species includes the type/offset and auxiliary keys, and
chooses the local abscissa \(x_c+r_tz\in X\).
All shifts and selections depend only on the template row and u,z
and not on \(H,b',x_0\). All paid bank values are in these
chart arrays: each superset species is still a full physical
type/offset fibre, not a slight different mask for each component.
Hence subtract the bank off-diagonal terms by the same C948 matrix
convolution, on the now-verified strict inner width. It computes
the **exact crossing-corrected data product values**, to be
linearly decoded later. It does not convolve trace decoder weights
into bank keys or first perform interpolation separately per bank use.
To form the two factors for every bank product, precompute the
trace-lane scalar linear sums for each physical vertex and each
auxiliary relative value, at most \(O(Q^2 q w\operatorname{polylog}Q)
=o(Q^3)\) by the stated p-dependent exponents. This covers literal
bank keys even if their two relative evaluation points differ.

## 3. Finish every private tape in linear quasilinear work

In each helper stage, the target delta is read as its corrected
value minus the evaluation at its own label of the known
off-diagonal shadow polynomial recovered from that stage's helper
values. [Fast trace private decoding §3](TRACE-LANE-FAST-PRIVATE-LINEAR-STAGES.md)
works with two consecutive, disjoint power intervals of a primitive
auxiliary element also modulo prime powers: use **Teichmüller
lifts** of that element. The \(x_e\) from distinct shadow exponents
are pairwise distinct modulo the data prime, hence all differences,
reciprocal powers, Vandermonde denominators and precomputed trace
normalizations are units over the unramified Galois ring.
The shadows are still supported in exponents \(<q-1\).
Thus the same rational-function / transposed Vandermonde identity
over the Galois ring solves the helper interpolation, followed by
multipoint evaluation at actual target labels; completing a full q
evaluation grid costs only \(O(q\operatorname{polylog}Q)\) per
stage. Polynomial multiplication by fixed polynomials may use
[Cantor–Kaltofen 1991](https://kaltofen.math.ncsu.edu/bibliography/91/CaKa91.pdf)
over a central coefficient ring; all multipoint remainder operators
are by fixed monic divisors. Only linear maps of data over the
coefficient-design module are needed. Simulate constant Galois-ring
scalings via a basis over the prime-power data coefficient ring
(\(O(\log Q)\) basis elements), and then apply the precomputed
linear trace, including the fixed sign and normalization. This
is the same normalized coefficient trace as C903, not an
extension-ring data product. No matter the data ring's
commutativity, a fixed central scale never interchanges two factors.

The total over \(Q^3/k\) packets and \(O(\log\log Q)\) stages
is \(O(Q^3\operatorname{polylog}Q)\), since \(q/k\)
is constant or polylogarithmic. Add the chart evaluation cost and
scatter each result to its unique physical output. For fixed
composite characteristic pad component product schedules to the
maximum size, glue the two gate-input values by coefficient CRT,
perform one product per padded slot, and reduce the paid product
values for the component decoders. This is the established
component-wise proof, and its extra linear factor is bounded.
For bounded integers use the modulus and size/recovery argument
of [bounded-integer modular §3](RR-COUPLED-BANK-EXACT-BOUNDED-INTEGER-MODULAR.md),
with at most \(O_C(\log Q)\) components (giving only another
polylog factor). Runtime uses precomputed fixed scalars reduced
modulo the indicated polynomial-size modulus; no bound on
preprocessing the design is implicit. This is not a statement
on arbitrary unbounded integer inputs.

## 4. Comparison

The earlier trace/rank theorem did not bound this bank accumulation,
and the previous Fourier treatment of the private legs expressly
excluded it. The signed all-degree chart theorem supplied the new
small-right-shift abelianization; here a bank term routes to a
**gate evaluation**, not directly to an output, and a separate
ordinary interpolation restores the output. The nearest prior
selected-entry comparisons and nonrectangular geometric scope are
as in the [signed all-degree proof](RR-ASYMMETRIC-STEERING-ALL-DEGREE-COMPILER.md)
§5; none of those prior displayed bounds is asserted impossible to
improve, and nothing here changes the exponent of full square
matrix multiplication. No publication.


Independent finite replay: `python3 replay_rr_asymmetric_steering_trace.py`.
With GF(9) geometry, GF(128) trace labels, 106 monomial helpers,
three lanes and M₂(F₂) data, all 729 literal outputs pass. All
26,487 actual gate corrections agree with isolated matched evaluations;
156,006 physical use locations reuse 147,339 literal bank keys.
Dropping the required chirp gives 69,336 wrong locations. The finite
test uses one injective class and one helper stage (targets outside its
helper interval); the full multi-class/two-helper uniform estimate
depends on the analytic bounds, not on this small fixture.
