# D09 — Audit of the parametric five-cut certificate

The E11 statement checks out, assuming the pinned square LITA identity:
for every integer \(d\ge13\), with \(R(n)=(n^3+9n^2+17n+12)/3\),
\[
R_{\mathbb Q}(\langle 2d-5,2d,2d\rangle)
\le R(2d)-39d-11.
\]
This is the five-cut theorem only; the seven subsequent eliminations in
the finite witnesses do not enter the proof.

## Algebra and coverage

* The pinned square input uses \(P=\bigl[\begin{smallmatrix}S&T\\0&-T\end{smallmatrix}\bigr]\),
  \(Q=\bigl[\begin{smallmatrix}T&0\\T&-S\end{smallmatrix}\bigr]\) with
  \(S^TT=T^TS=I\). Apply \(P^T FQ\) to the matrix of coefficients in all
  three factors, preserving the trace identity. The symbolic entries are
  exactly the resulting signed coordinate coefficients: read the
  appropriate columns of P and Q, then apply the LITA X completion,
  Y row and column corrections, and H weighted half sums. I compared
  the formulas line by line with the pinned even LITA source. In the
  triangle family the only moved factor scale is the product of the
  weights and sign (position independent), so cyclic cube reindexing
  is legitimate. In ordinary edges the sole omitted
  three-cycle-pair is precisely the exceptional fixed edge (0,1).
  Boundary and center terms agree with the pinned ordering and scale.
* In the oblique fill, the other factor is zero on the deleted shared
  coordinate; varying the deleted row/column thus has no trace
  contribution. Covariance under permutations of the \(m=d-6\)
  remaining ordinary labels induces the two blocks
  \(\bigl[\begin{smallmatrix}A&mT\\D&E+(m-1)N\end{smallmatrix}\bigr]\)
  and \(E-N\) for mean and deviations respectively. Twelve fixed pivots
  and two linearly independent ordinary pivot types per label give exactly
  \(12+2m\) pivots for \(2d\) free entries. I verified both products of
  both rational-function inverses independently at each of five cuts.
  All denominators in matrices or inverses are 1 or \(m+4\) up to constants.
  The mean also divides by m; the square stage may divide by powers of
  \(m+4,m+5,m+6\). None vanishes in the claimed domain.
* Enumerating coordinate equality types on seven explicit ordinary slots
  and canonicalizing all remaining unnamed slots independently proves
  exhaustiveness (a term names at most three ordinary slots, and a
  matrix coefficient needs only two more). Since each fill is equivariant
  and deletes only one fixed slot, induction validates these patterns for
  every m in the domain. In total 46,628 symbolic coefficient zeros hold
  in \(\mathbb Q(m)\). Each of the 284 orbit keys was verified to occur in
  the pinned support and to be new across all stages, so there is no
  double counting. Cumulative kills are \(7m+42\), \(16m+96\),
  \(23m+134\), \(32m+193\), \(39m+245\). They contain only zero/one
  ordinary label. The final count is \(245+39(d-6)=39d+11\).
  Earlier dead terms remain dead since all subsequent operations are
  linear maps on the surviving coordinates.

Run in this directory (uses E only for the symbolic engine and source
fixtures, not for generated outputs):
`SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B audit_E_symbolic.py`.
Audit output is `audit_E_symbolic_result.json`.

## Reference and scope

The existing two-cut theorem gives at best \(R(2d)-16d-1\) if followed
only by cropping; the five-cut bound subtracts a further \(23d+10\).
The public LITA generator supplies the uncut squares. The public oblique
projection algorithm is an important precursor but its published explicit
examples stop at max 30; the specific uniform five-cut orbit treatment
is not supplied by that recipe. This is a new fixed-form family relative
to the scrutinized references, not uniformly the smallest bound: already
cropping Strassen tensor LITA from a square of side \(2(d+(d\bmod2))\)
gives 117,362 at \(d=34\) against the new formula's 117,735 and 477,876 at
\(d=55\) against 478,438. It wins asymptotically. Do not equate any of these
counts with measured time, improved exponent, or arithmetic over
\(\mathbb Z[1/3]\).

Separately the d20 witness passed the independent A-first 128-bit audit:
35×40×40 in 25,566 active rational products (3,136,000,000 coefficients,
zero violations). The cap64 Q/Z prior comparison is 25,977 including the
old personal results, 26,103 external only. See `audit_E128_d20_result.json`
and `audit_E_d20_closure_result.json`. All four independent exact runs in
D checked 8,144,682,656 coefficients.

## Stronger parameter domain from an independent bridge

Replace the ordinary mean by its total \(s=\sum_j x_j\).
The exact reduced system is then
\[
\begin{pmatrix}A&T\\mD&E+(m-1)N\end{pmatrix}
\binom{x_{\rm fixed}}s
=\binom{y_{\rm fixed}}{\sum_j y_j}.
\]
Each individual ordinary entry is obtained from
\((E-N)^{-1}(y_j-Dx_{\rm fixed}-Ns)\).
Unlike the mean formula this never divides by m. At m=0 the summed
RHS is zero, the block matrix is upper triangular, E−N is invertible,
and the fixed solve reduces to Ax=y. The set of six fixed physical
labels remains distinct down to d=6. Existing coordinate orbits are just
the attainable subset of the equality patterns already tested.

`audit_E_sum_bridge.py` implements these substitutions independently
of the mean form. Both products of both inverses were checked again at
each of the five steps, only denominators {1,m+4} occur, and every
vanishing orbit checked again exactly in Q(m). For m=0, an orbit with one
ordinary label has multiplicity zero; all 245 fixed terms are still
certified to vanish. The same proof now holds for **every integer d≥6**,
without asserting improvements over alternative algorithms for the smaller
formats. See `audit_E_sum_bridge_result.json`.
