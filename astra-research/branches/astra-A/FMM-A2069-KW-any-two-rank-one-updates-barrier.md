# A2069 — All two-rank-one coefficient updates are blocked on the new chart over F2

A2068's localization restriction can be removed entirely. Under the
same pairwise-disjoint intrinsic packet marginals in all three modes,
and exact rank-tightness of every maximal binary two-packet fusion,
take arbitrary rank-one matrices Z=x⊗y and W=u⊗v, anywhere in the
opposite pair space. Update fixed slice banks by
M_g → M_g + c_g Z + d_g W, with two binary coefficient relations
Σ_g c_g a_g = Σ_g d_g a_g = 0. No choice shortens the tape, even
refactoring every updated matrix optimally. A2052 and A2061 verify
the hypotheses for all three modes of A2031.

Call a rank-one matrix *localized* if both its factor lines lie in
the opposite marginals of the same original packet. A sole rank-one
update can decrease a group only in a packet in which it is localized,
by the rank estimate in A2067. Any affected group having correction
rank k can decrease only when the two marginal intersection
dimensions sum to more than k. All arguments below use only those
rank estimates, pointwise-preserving projections and the certified
fusion ranks.

## Neither matrix localized

If Z+W has rank zero, there is only one effective update.
If Z+W has rank one and is not localized, no possible correction
causes a rank decrease. If it has rank one and *is* localized,
switch the two generators to Z+W and one of Z,W and use the case
below.

If Z+W has rank two, a decrease requires one of its entire
two-dimensional marginals in the affected packet. There can be
only one such decreasing packet p (two different possible decreases
would require the sum of their intersections with the update's
marginals to exceed four, but pairwise disjointness caps it at four).
Assume its column marginal lies in B_p; the row-marginal proof is
symmetric. Both x,u then belong to B_p, while neither y nor v is in
C_p. For a group to decrease, the row span meets C_p along y+v, so
choose a projection preserving C_p that sends v to zero and y to
y+v. This shows that the total gain in p is at most one (the
projected correction is rank at most one) and that it requires
Σ_(g in p)c_g a_g ≠ 0.

A strict global gain would therefore need zero cost in every
exterior group, each already nondecreasing. An exterior group with
both coefficients nonzero costs something: its column overlap is
zero and its row overlap cannot be two, since y+v lies nontrivially
in C_p. A single Z costs something unless y lies in the exterior
packet row marginal, possible for at most one other packet q.
Thus c is supported only in p and at most one such q. Pairwise
disjointness of their slice marginals forces the c contribution
within p to vanish. Contradiction.

## One localized, one not

Let Z be localized in p and W not localized anywhere. Only groups
in p can decrease: a rank-two Z+W decrease requires a whole
two-dimensional marginal in a packet, hence one of the lines of
Z there; a rank-one Z+W retains a factor line of Z. On a side where
the factor of W lies outside p, retract onto the corresponding
packet marginal while killing that factor. This projects the p
correction to its Z part, so the total gain within p is at most
one, requiring a nonzero c-contribution there. All exterior costs
must be zero.

An extant exterior c-coefficient must have d=1 as well, since
a lone Z would cost one. If Z+W is rank one, it retains one factor
line from p, so for a zero-cost exterior update its other line
must belong to the exterior packet. This can happen in at most
one packet, and no c relation can have nonzero p contribution.
If Z+W has rank two and either factor of W is in the corresponding
marginal of p, then the corresponding two-dimensional correction
marginal is entirely in p. Every exterior both-update costs
something, because the other marginal contains a line in p and
cannot have exterior intersection of dimension two.

In the only remaining case both factors of W are outside p, and
an exterior packet can have zero cost for a both-update only if
its two marginals meet the two correction planes in nonzero
lines. These lines must be u+s x, v+t y for s,t∈F2. By pairwise
separation, there are at most two such packets (one per s and one
per t). There must be two to allow a nonzero p c-contribution,
since the slice marginals of just two packets are disjoint.
Type (s,t)=(0,0) would localize W, contrary to assumption.
Thus the two types are necessarily (0,1) and (1,0), in packets
q₁,q₂. Any exterior W-only zero-cost update must lie in q₁ or
q₂, since it requires membership of u or v in its respective
opposite marginal; those lines are already occupied there.

All corrections are now confined to p,q₁,q₂. Moreover x lies in
B_(q₁)+B_(q₂), since u and u+x are present in those two marginals.
The maximal pair fusion of q₁,q₂ therefore also contains p,
and its original rank is tight. The putative saving is inside
that fixed subtotal, contradiction.

## Both localized

If in the same packet, exterior rank charges pay the local
correction's entire tensor rank as in A2068. If in different
packets, A2068 proves that any possible gain lies entirely in
their exact rank-tight fusion and is hence impossible.

## Limits

The inequality does not cover two matrix update directions
when at least one correction matrix has rank above one, three or
more rank-one update directions, or changes of the slice rays.
This is not a global rank lower bound and does not exclude
ordinary two native-plus operations, which can add new slice rays.
