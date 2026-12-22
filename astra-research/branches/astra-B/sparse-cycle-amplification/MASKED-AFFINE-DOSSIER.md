# Affine incidence width amplification — internal proof map

**Operator.** Independently supplied width-w data row for every
line (a,b) and column for every point (x,y) in the same finite
label field F_Q. Compute only pairs with y=ax+b, a total of Q³
scalar outputs. Distinct outputs have distinct ordered monomials,
so field output flattening lower bounds Q³ products. All formulas
use signed ternary coefficients modulo the data ring's canonical
integers; labels/auxiliary field arithmetic are setup, not data.

## Strongest statements

- **Audited signed, all associative unital data rings:** width
  \(Q^{1/150}\) for binary labels and \(Q^{1/166}\) for ternary
  labels; for every other fixed odd label prime p, \(Q^{1/(55p)}\).
  All sufficiently large extension degrees, ordinary exact
  \(Q^3+O(Q^{3-\eta})\) ordered scalar products. Main theorem
  RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md, independently
  checked in ../../astra-C/C-AUDIT-B-ordinary-divisor-overshoot.md.
  The support lemma RR-PRODUCT-PALETTE-AND-PACKED-ROLES.md has
  an independent audit and 29,640 exact crossed-pair checks.
- **Separate positive data characteristic / bounded integer CRT:**
  width \(Q^{1/82}\) binary labels and \(Q^{1/90}\) ternary labels,
  with the new geometry and existing trace tape. See
  RR-ORDINARY-DIVISORS-POSITIVE-DATA-AND-MODULAR.md; only the
  fixed positive characteristic result is an ordinary rank claim,
  bounded integers charged in modular word-products. No total
  operation count at these widths.
- **Intrinsic lower:** \(\underline R,R\ge Q^3+Q^2(w-1)\) over
  all fields (geometric border rank included); the polynomial
  leading-one ceiling above width exponent \(2/3\) follows from
  C921's exact one-sided cloning to a dense \(Q^2\times w\times Q\)
  product and Williams's rectangular theorem. C918 remains
  stronger pointwise in part of the larger-width regime. Neither
  lower result establishes the actual transition width.

### Earlier proof stages, for provenance

- **Odd p=3, all Q=3^m, including odd m:** for sufficiently large
  m and all w≤Q^(1/10000), Q³+O(Q^(3−η)) ordered products over
  any associative unital data ring. Inverse-fibre matching with
  symmetric odd-label offset, proof
  RR-INVERSE-FIBER-ALL-TERNARY-AFFINE-MASK.md.
- **Every fixed label prime p:** positive width exponent depending
  on p, all large extension degrees m, same ordinary leading
  constant and all data rings. Binary and generic odd proof in
  ../../astra-C/C-FMM-910-all-label-degrees-inverse-graph-affine-mask.md.
  The generic odd parameter is alpha<1/[600(6p+8)(p+1)].
  The independent audit of that generic odd parameter and
  tower/evaluation arguments passed; C's projection/finite replay
  and independent replays must be distinguished from proof.
- **Separate norm-one route** (no inverse-graph estimate, requiring
  a square label field): RIEMANN-ROCH-POLYNOMIAL-WIDTH-AFFINE-MASK.md
  supplies odd proofs including all Q=3^(2m); its genus-zero
  fixture replays 2,187 complete ordered width-three outputs on
  M₂(Z), 2,592 product evaluation components and 17,496 crossing
  identities. Binary C909 §§1–2 independently audited, report
  AUDIT-C909-RR-BINARY-TOWER-AND-FIBRES.md. Neither finite replay
  substitutes for the asymptotic tower and character estimates.

## What makes the construction work

Evaluations from one Riemann–Roch space at many small places
and at one high-degree place give a quotient map with a
restricted multiplication property: on prescribed subspaces,
evaluation of zλ is positionwise multiplication. Put both s
and its reciprocal into the same affine RR fibre by a
Kloosterman estimate. This supplies many-label matchings in
each projected-type fibre. The unexposed physical pairs stay
in a small bank, and row/column pair factors are literal
lane-products reused across matchings. The C892 internal tape
handles each matching with approximately one private gate per
desired output rather than one per lane. Small index
pools alone do not prove the product count: the counted
physical bank uses Q³/|type| pairs per prescribed type and offset
in the projected scheme.

## Comparison and restricted lower bounds

- The original pinned repo operator was the same incidence
  mask at width two, with isolated six-cycle cancellation
  accounting. The new exponent is the positive power of Q in
  supported *width*, not a dense multiplication exponent.
- [Uznański 16 December 2026](https://github.com/izulin/thinmatmul)
  already gives leading-one products and quadratic total
  operations for ordinary dense thin widths \(N^\beta\) with
  \(\beta<1/2\), including arbitrary rings. Our dense
  .1733/.2075 constructions are alternative weaker methods, not
  advances over that paper. The dense theorem does not retain
  this incidence mask simply by calling each dense physical
  rectangular hull at the requested product price.
- C's physical-coordinate-preserving rectangle cover lower
  is Ω(Q³√w), in its cover model. A different B lemma
  (ON-MASK-STAR-GATE-OVERHEAD-LOWER.md) allows unrestricted
  linear output routing but disallows off-mask monomials in
  every individual product; then r≥[2w/(w+1)]Q³ as all dyads
  are row or column stars. Neither lower says anything about
  the unrestricted exact rank at widths beyond those proven.
- No all-arithmetic/time claim here. Searches for prior work
  on the same physical incidence mask did not identify a
  primary source for this particular bound. That is not a
  priority claim, and the proof is not publicly published.

## Unrestricted lower bound beyond flattening

MASKED-MULTIPLICATION-GLOBAL-KOSZUL-LOWER.md proves on every graph
\(R\ge M+\lceil M(w-1)/\Delta\rceil\) over all fields for max
column degree \(\Delta\), with a refined irregular degree profile.
In particular the affine mask requires at least \(Q^3+Q^2(w-1)\)
products; this holds also for geometric border rank, not just for
a star, locality or rectangle model. An explicit Cauchy projection
and a Vandermonde-wedge kernel calculation give the rank. C's
independent proof audit passed; finite fixtures check 112 exact
blocks in characteristics 2, 3 and 17. This does not close the
additive gap to the asymptotic upper, but it explains why one
cannot attain leading coefficient 1 up to widths a fixed positive
fraction of Q.

## Subsequent refinements (each proved/file-separated)

1. RR-REFINED-TOWER-BINARY-TERNARY-AFFINE-MASK.md refines the
   descended tower into degree-p steps by a Frobenius-stable
   kernel flag. This allows width \(Q^{1/2500}\) on both 2 and
   3 labels in the original all-rings model. C's independent
   audit checked the semidirect descent, degree-place counts,
   and parameter slack; the corrected original Drinfeld–Vlăduţ
   citation is 10.1007/BF01083182.
2. RR-COUPLED-BANK-AND-BINARY-POLAR-INTERCEPT.md then couples
   each crossing's forced-zero roles with its own offset choices,
   not a product of global unions. In label characteristic two,
   a label-only quadratic intercept puts the offsets for a ray
   z into a space with at most \(2^{\mathrm{wt}(z)}\) choices.
   The systematic enumerator therefore gives all-data-ring
   width \(Q^{1/550}\) for binary labels and \(Q^{1/1500}\) for
   ternary labels. C audit 88037843… passed and the independent
   polarized replay checks 15,360 physical crossings,
   1,024 \(M_2(\mathbb Z)\) outputs, and exact weighted generator
   averaging.
3. RR-ODD-DEGREE-TWO-COUPLED-BANK.md (separate proof, independently
   audited) improves all fixed odd label primes
   using degree-two places, including nontrivial lifts of
   prime-field starting values; with p=3 it allows \(Q^{1/1000}\)
   in the same signed all-rings setting. This does not need
   the refined degree-six tower.
4. RR-COUPLED-BANK-POSITIVE-DATA-TRACE.md and branch C's C917
   give wider widths for **fixed positive data characteristic**
   using trace-class banks. Those coefficients are in the data
   prime subring, not always ±1; they cannot be silently extended
   to characteristic zero. C917 gives mixed data \(Q^{1/290}\)
   on binary labels, \(Q^{1/710}\) on ternary labels; aligned
   binary prime-power data reaches \(Q^{1/270}\).
5. Different problems called sparse output multiplication can
   assume the **whole** product is sparse, rather than asking
   for a prescribed projection of arbitrary inputs; e.g.
   [Output-Sparse Matrix Multiplication Using Compressed Sensing](https://drops.dagstuhl.de/storage/00lipics/lipics-vol392-approx-random2026/html/LIPIcs.APPROX-RANDOM.2026.40/LIPIcs.APPROX-RANDOM.2026.40.html).
   Such an assumption is not made on any omitted entry here.
## Explicit prior-method falsification checks for the surviving scalar mask

These checks are of known **constructions**, not lower bounds against
all algorithms. They concern \(H=S=1,\ \mu_1=1\); the attempted
higher-dimensional and pure-power novelty does not survive the
stronger dense-rectangle comparators, documented in
RR-VECTOR-INTERCEPT-GLOBAL-CODE-POWER.md and branch C's C933.

1. **Dense thin product then restrict outputs.** The ambient sides are
   \(N=Q^2\), so the output-size scale is \(Q^4\), not the desired
   \(Q^3\). A leading-one dense formula is not a leading-one formula
   for the projection merely by ignoring some final outputs:
   intermediate products may still have nonzero coefficients on
   those retained. A better clipped formula would need a separate
   structural argument.
2. **Dense algorithms on output rectangles.** The affine mask is
   \(C_4\)-free: two lines and two points determining all four edges
   would give two distinct common points of two distinct lines.
   Thus an on-mask complete rectangle has a singleton side. The
   stronger quantitative barrier in C912 covers even off-mask
   rectangles and lane splits but is explicitly a coordinate-cover
   model, not an unrestricted rank bound. This is different from
   the \(H\ge2\) diagonal vector masks, whose separated coordinates
   *do* give large complete blocks.
3. **Known one-sided sparse multiplication, by transposition.**
   Cyclic rotation is legitimate and transforms the tensor to
   multiplying a \(Q^2\times Q^2\) sparse matrix with exactly
   \(Q\) structurally nonzero entries everywhere per row or column,
   by a \(Q^2\times w\) dense matrix, returning a dense \(Q^2\times w\)
   product. But the classical aligned heavy/light algorithm on
   the shared dimension has one uniform degree class. Its light
   formula pays \(Q^3w\); its heavy formula without any reduction
   pays the dense \(Q^2\times Q^2\times w\) shape. Even with the
   current exact rectangular exponent the latter costs at least
   \(Q^4\). The symmetric-input guarantee of
   [The Time Complexity of Fully Sparse Matrix Multiplication](https://arxiv.org/abs/2309.06317)
   uses total input size \(m_{\rm in}=\Theta(Q^3)\); rotated output
   size \(m_{\rm out}=\Theta(Q^2w)\) has
   \(r=(2+\log_Q w)/3\), below the almost-linear-in-output regime
   of that theorem. Its displayed exponent does not certify
   \(Q^3(1+o(1))\) here: at \(\sigma=1\), the solving dense shape
   \((0,1,r)\) already has exponent \(1+r>1\). This is no
   assertion that other sparse algorithms cannot be specialized.
4. **Outer power of a one-shot formula.** Even on the simpler
   regular pure-power masks, our proof would use an unnecessarily
   complex alternative: the fixed-coordinate dense rectangles
   proven in C933 strictly dominate it in width. This does not
   derive the \(H=1\) near-leading bound as \(Q\to\infty\).

Comparison target remains exact ordered products of an explicit,
prescribed \(C_4\)-free affine mask on unpromised inputs. No
priority claim against all literature or dense exponent change.
