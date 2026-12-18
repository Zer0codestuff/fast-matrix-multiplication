# D12 — Sixth cut and interoperability of the five/six E cuts, E12, and C17

Using a sum-based block inverse, the sixth cut on the third role at the
second-colour coordinate of the fixed vertex L is valid for d≥6. The
shape is (2d−5,2d,2d−1), with independent certificates for 3,278
zero rational-function coefficients, 15+2m dead terms (m=d−6), and no
valid-domain poles. The pure six-cut bound is R(2d)−41d−14.

The C17 five-to-four move can be expressed just using the three raw
factors A,B,C of the five pinned boundary terms at vertex f2 and
offsets 0,14,15,16,23. Its sufficient conditions are
```
C14 = C16 = C15 + C0
C15 = C23
B14 = B16 + B0
A14 + 2 A16 + A15 + A23 = 0 .
```
All five corresponding symbolic linear-factor identities (splitting the
first chain into two) were checked at cut levels 2, 5 and 6. With
X=C14, Y=C15, Z=C0, F=B14, H=B16, U=B0, G=B15, J=B23, V=A15+A23,
the four new products in source order (A,B,C) are
```
(-A14-A16)⊗(H-2F)⊗X,
A15⊗(G-J)⊗Y,
V⊗(J+U)⊗Y,
(V+A0)⊗U⊗Z.
```
A direct expansion verifies the original five-product tensor.

The five boundary tags are distinct from every killed tag through six
cuts. Neither E12 pair relation nor either merge modifies these five
terms. All 17 death tags of the sixth cut are disjoint from E12's 7
subsequent removed fixed terms. Moreover, whenever E12 modifies a live
term which the sixth cut eliminates, its modified axis is different
from the axis on which that term is zero after projection. Thus applying
the exact same sixth-cut projections to the E12 identity cannot resurrect
any counted zero, and conversely every E12 zero remains zero under the
sixth projection. Add the C17 replacement last.

Using E12's exact seven-term certificate, the cumulative results are
\[
\begin{aligned}
 R_\mathbb Q(\langle 2d-5,2d,2d\rangle)&\le R(2d)-39d-19,\\
 R_\mathbb Q(\langle 2d-5,2d-1,2d\rangle)&\le R(2d)-41d-22.
\end{aligned}
\]
D's sum-based audit removes the 1/m elsewhere in the cut proof; the E12
double-count factor also simplifies without a pole:
if c distinct names are shared between the a term labels and b row
labels, \((m)_a (m-a)_{b-c}/(m)_b=(m-b)_{a-c}\).
For an existing row (b≤m), the factor vanishes when the source orbit
does not exist (a>m); formally absent rows need not be checked.
The remaining E12 coefficient poles are outside m≥0, so no change of
domain is necessary, once those exact certificate identities are used.

Artifacts: `audit_E_six_sum_result.json`,
`audit_E_C17_compatibility_result.json`, and the separately controlled
cap64 arithmetic in `audit_E_six_scope_result.json`. This evaluates the
second-colour L cut, not any other proposed sixth cut; such cuts require
a fresh support/compatibility check.

## Stronger independent partial-cut audit and d20 realization

I verified A0 and A2 with exactly sum-based full invariance (no 1/m),
two-sided inverse checks, and 5,992 and 5,376 symbolic zero coefficients,
respectively. Both degree domains extend to d≥6. A0 cuts an A0 coordinate
on the first index, A2 cuts an A2 coordinate on the third index.

* A0 pure kills 46+4m new terms, so R−43d−33. With C17, all five source
  terms survive and another term is saved, giving R−43d−34 on
  (2d−6,2d,2d). Five of E12's seven removals already occur under A0.
  Two further A0-dead terms are resurrected by the first E12 update:
  coefficient 1 on each and its projected pivot C factor has a nonzero
  coordinate 1. Hence applying all E12 then A0 gives no additional net
  bound beyond A0 (the last 2 removals offset these resurrections).
* A2 pure kills 31+5m, so R−44d−12. E12 adds all seven with no
  overlap and no resurrection. C17's old slot 0 was killed on C, which
  is exactly Z; after the bridge its fourth new term is also zero.
  Consequently projected 4→3 replaces unprojected 5→4, still saving
  one. Combined bound: R−44d−20 for (2d−5,2d−1,2d).

For d20, replay from the existing E20 five-cut 7-elimination recipe,
then apply the certified A2 partial fill and bridge. The actual
35×40×39 oriented output has 25,464 active rational products and all
2,981,160,000 Brent coefficients verified exactly by the independent
A-first unsigned 128-bit checker; SHA
`72cf9526ac5aadac138db299f5c597456b41700006c7d1e5c0cf22ba08947982`.
Artifacts: `audit_E_partial_C17_result.json`,
`materialize_E_partial_C17.py`, `audit_E_A2_C17_d20_exact.json`.

## Final pair-orbit merges after A2

The independent sum-fill engine also checks all 2,204 coefficients of
the eight post-A2 pair proportionality rules from the augmented E12
certificate. Ratios are ±1 and none of these term tags is removed or
changed by C17. The source/destination tags are all distinct, the
two ordinary rules each have m images, and the six fixed rules add
six more removals. Each merged third factor is symbolically nonzero.
Thus the combined A2/E12/C17 family improves by a further \(2m+6\):
**\(R(2d)-46d-14\)** for \(d\ge6\), with the same shape
\((2d-5,2d-1,2d)\). See `audit_E_A2_pairmerge_symbolic_result.json`.

A separate primitive-pair merger independently removed all 34 terms
at d20 from the verified 25,464-factor witness. It found no second
pair-merge pass and no fixed-factor block with an immediate side-span
drop afterwards. The resulting 35×40×39 oriented output has **25,430**
active rational products and all 2,981,160,000 Brent coefficients
verified again with zero defects; SHA
`a6bd73a430bc16815f30da72e84b5b25841e1340436e1ea088b66f3e4533fa3b`.
This saves 147 versus the prerelease Q/Z cap64 comparator 25,577.
The E branch independently materialized d27 at 60,290, reduction 422
against the same scoped preexisting comparator. These are bounded
comparisons, not claims about every size or about scalar additions.
