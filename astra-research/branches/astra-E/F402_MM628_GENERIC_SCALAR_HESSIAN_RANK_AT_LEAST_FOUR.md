# A generic scalar Hessian rank-three chart cannot give a rational 6×2×8 algorithm of rank ≤71

This is a chart obstruction, not a global new rank lower. It uses the
exact projected two-row Koszul argument of F393 and the public
[Cattani–Dickenstein Gale classification](https://arxiv.org/abs/2105.00302)
only for the extremal six-dimensional active case.

## Exact restoration of discarded output coordinates

For any output map Q: k^s⊗k^m→W of rank sm−δ, the projected two-column
multiplication (X,Y)↦Q(XY) has rank at least
  R⟨s,2,m⟩ − 2δ.
Choose sm−δ **coordinate** basis vectors e_j whose images under Q are
a basis of im Q. Let L be the right section taking that basis back to
the same e_j. Then I−LQ kills all chosen coordinate vectors. For each
of the δ remaining coordinates j, add back (XY)_j·(e_j−LQ e_j);
(XY)_j is an ordinary length-two dot product and costs exactly two
scalar products. The deleted-output subspace itself can be arbitrarily
oriented; using coordinate sections in the output domain makes the
cost two per removed dimension, rather than a bound depending on s.

A self-contained basic lower is R⟨s,2,m⟩≥(s+1)m: project the output
to the last s−1 physical rows. Since those coordinates are spanned
by the rank decomposition output factors, select (s−1)m of its terms
whose projected output vectors form a basis. Quotient the full output
by the span of those actual output vectors, deleting those terms.
Their span meets the first output row trivially. Restrict X to that
first physical row; the remaining tensor is injective on the whole
right input (two rows of length m), so at least 2m terms remain.
For 4≤s≤m one may also use the stronger existing [Justus42 stage17]
(https://github.com/Justus42/matmul-rank-n2m) bound (s+2)m+s−2;
it is background, not a new unconditional numerical claim.

## Active-span inequality for the moment chart

Use F377 and split the original rank terms into inactive and active
projective left groups. Inactive groups contribute I₂⊗S and cost
at least 2 rank S. Their grouped rank-two pencils contribute zero.
The aggregate of all active groups then contributes I₂⊗(Id−S).
Fix a generic t and let s be the dimension of their left evaluation
span. The active diagonal slice Id−S has left support in that span,
because it can be written using only λ_r(t) and the top right
coefficient (their aggregate off-diagonal slice is zero). Split the
primal left space into the common annihilator X₀ of dimension n−s
and a complement X₁ of dimension s.
On X₀⊗k^m, S is identity. If the restriction Q of Id−S to X₁⊗k^m
has kernel dimension δ, then S is also identity on this disjoint
kernel. Thus rank S≥(n−s)m+δ. Apply output restoration to the active
aggregate (restrict inputs to X₁):
  R ≥ 2((n−s)m+δ) + R⟨s,2,m⟩−2δ
    = 2(n−s)m + R⟨s,2,m⟩.
For s=0 the active aggregate is zero, giving the naive 2nm lower
directly. The formula uses only the counts of disjoint original
term groups, not unknown direct-sum additivity.

At n=6,m=8 any rational R≤71 therefore needs s=6: for s≤4 the
elementary bound already gives (13−s)·8≥72; for s=5 even the
existing lower R⟨5,2,8⟩≥59 gives 16+59=75. This also handles the
five-dimensional non-extremal Gale classes without resolving their
arrangement geometries.

If the generic scalar Hessian rank is ≤3 and s=6, the Gale bound
is attained; Prop.4.17 forces three independent balanced 2-planes.
Apply F393's per-plane exact projected 2-row Koszul bound, or
just sum its three active costs ≥1.5 times their output ranks.
The latter sum is ≥1.5·rank(Id−S)≥1.5(48−rank S). Adding the
inactive cost 2 rank S gives R≥72+rank S/2≥72.
This contradicts R≤71. Hence any rational candidate in that range
must have generic scalar Hessian rank at least four.

Continued scope: output moment rank and scalar Hessian matrix rank
are different. The result excludes scalar rank≤3, not output rank≤3
without a further integrability argument. No global exclusion of
rank68,69,70,71 is asserted.
