# The full-lane lower bound survives arbitrary output quotients

**Candidate extension of the independently audited regular-mask
theorem.** Let G be balanced D-regular with E=ND edges and let H
be any h-dimensional subspace of its output space. Quotient
the original masked tensor's output by H, and keep the original
two physical endpoint spaces. Over every field, uniformly
for \(w\ge2\),
\[
  R(T_{G,w}\bmod H)\ \ge\
        (E-h)+(w+1)N-(w+2)h/D-O(N/\sqrt D).                 \tag{Q}
\]
The O constant is absolute as D grows. In particular at fixed w,
any \(o(E)\) output-deletion pattern (even very nonregular after
deletion) or arbitrary quotient by \(o(E)\) output directions
retains a full \((w+1)N-o(N)\) additive lower above the actual
output dimension. This is exact rank only. A coordinate slice
or linear mixture is treated by its quotient kernel, not by an
assumption that the remaining physical graph is regular.

The proof below reuses all interfaces of
[the full-lane lower](RR-REGULAR-SCHUR-FULL-LANE-LOWER.md)
except the high case must absorb original output-kernel directions.
The independent earlier [F275 width-two quotient audit](../../astra-F/F275-independent-audit-B-affine-schur-output-loss-and-slot-count.md)
verified the underlying one-quotient kernel argument on other
fixtures.
Neither that audit nor the regular base theorem is by itself
an independent audit of the whole new composition.

## 1. High prefix after the initial output quotient

First work at width two and let \(R=R(T\bmod H)\).
If \(R>(E-h)+3N\), the claim is immediate, so assume not.
The output map W has rank E−h. Work over an algebraic
closure, choose generic lane directions and a generic row
test \(u_0\) so \(D_0\) is invertible just as in the
regular theorem. For wrong-lane inputs U (physical scalars
on the entire right, dimension N), \(J=D_0 Z(U)\) lies
in \(\ker W\). Now we must allow a right encoding kernel:
\[
                   N-h/D\le\dim J\le N .
\]
In fact if a physical subspace X of wrong-lane inputs is
killed by all \(\beta\)-forms, varying the left input in the
correct matching dual lane produces graph outputs supported
inside H. On any physical row the span of those outputs
has dimension the rank of the restriction of X to that
row's neighbor columns. Choosing \(\dim X\) independent right
pivot coordinates shows the sum of these ranks is at least
\(D\dim X\) (each pivot column has D incident rows). Hence
\(D\dim X\le h\), as claimed.

Set \(d=D-1,j=\lfloor\sqrt D\rfloor\) and use the generic row
tests/subspaces \(S_i,r_i,\tau_i\) as in the regular theorem,
but using the actual J and output W of the quotient
decomposition. The dimension of J is its generic rank on a
nonempty open locus, so rank-by-augmentation and every
common-partition test still work. These image ranks satisfy
\(r_d\le R-(E-h)-\dim J\le2N+h/D\), and hence
\(\tau_j\le r_j/j=O(N/\sqrt D)\) uniformly since \(h\le E\).

The commuting-diagonal skew proof after quotient is not an
exact edge equation: its \(x\)-kernel can have dimension up
to h. In precise notation the same calculation on \(\Phi(x,c)=0\)
gives the image of
\(\sum_i u_i(a)(x_i)_b\) on original edges modulo some
columnwise multiples of \(u_0(a)\) contained in the image
of H in that quotient by columnwise multiples. The map
from the d input scalars per column to the latter edge
quotient is injective by neighborhood-wise Vandermonde
independence. Thus the x-projection of this kernel has
dimension at most h, not \(dh\); on x=0 the c-kernel is
\(\ker H_{\rm skew}\) as before. This gives
\[
          dN+\operatorname{rk}H_{\rm skew}-h
                     \le r_d+d(R-(E-h)-\dim J).
\]
Use the same iterated skew lower
\(H_{\rm skew}\ge (d-j)r_j\). Therefore
\[
 R\ge (E-h)+2N-h/D+(1-j/d)r_j-(r_d+h)/d .                 \tag{Q1}
\]
All tensor coefficients of the output quotient enter only
through linear W, not through the scalar input normalization.

## 2. Small/large block charge in the quotient

Perform the same tangent compression on \(F_{u_j}\)
modulo \(S_{j-1}\), giving \(\tau_j\)-codimensional physical
spaces P in three generic lane snapshots. Their common
coordinate stabilizer partition is chosen in the same
nonempty open locus. The partial **quotient tensors** are
scalar lane identities on right subspace \(V_*=\cap_i P_i\),
of codimension \(s\le3\tau_j=O(N/\sqrt D)\).
Inactive indices vanish after restricting both right lanes,
since they vanish along two distinct wrong-lane lines on
\(V_*\). This remains true even if some additional original
C factors themselves became zero upon the initial quotient:
work in a minimal nonzero-term decomposition of that
quotient from the start.

For the restriction to \(V_*\), let its actual output image
dimension be e'. Choose \((E-h)-e'\) quotient decomposition
terms with independent output factors modulo that image,
kill them by output rank lift, and project each partial
block's remaining factors onto its actual image \(C_\ell\).
Exactly the regular proof gives
\(\sum_\ell\sqrt{\dim C_\ell}\le R-(E-h)\le3N\).
Declare blocks large for \(\dim C_\ell>D\); they number at
most \(3N/\sqrt D\). Quotient out the images of the small
blocks. The additional output loss \(k\) is at most
\(3N\sqrt D\). The representation now uses only large
original indices. On the literal original graph's
restriction to \(V_*\), the total output kernel of these
operations is a subspace of dimension at most \(h+k\):
the initial H has dimension h, the rank-lift quotient is
injective on the intermediate actual restricted image,
and the final small-block quotient loses at most k there.
No new directions are lost by independently projecting
each block's factors onto its own image.

By the two physical pivot estimates applied to that total
loss, the two factor code dimensions on the union of
large original indices are each at least \(N-s-(h+k)/D\).
For the A estimate choose independent physical pivot rows in
the offending left kernel and physical pivot columns for
\(V_*\); at least \(D\dim X-Ds\) original requested edges
are visible in their product. For the B estimate choose just
physical columns in the offending right kernel, activating
all left rows; at least \(D\dim Y\) original projected edge
coordinates are then visible. These are counts in the original
regular graph, not in the output quotient graph. If either
factor inequality is nonpositive the target lower on \(r_j\)
in the next display is vacuous; otherwise Kneser applies on
the nonzero large-block space. As before its stabilizer count
is the number of retained complete blocks. The large Schur
space lies inside one of dimension at most \(N+r_j\), yielding
\[
                     r_j\ge N-2h/D-O(N/\sqrt D).
\]
Substitute into (Q1), use \(h/(D-1)=h/D+O(N/D)\)
from \(h\le ND\), and \(r_d\le3N\). This proves
\[
                       R\ge(E-h)+3N-4h/D-O(N/\sqrt D).
\]

## 3. Lift from width two with the correct discarded-lane loss

Restrict A to the retained two lanes of a width-w decomposition
of the quotient. Its tensor depends only on the matching
retained B factor space. The rank of the original B encoding
modulo that retained B factor space is at least
\((w-2)(N-h/D)\): dually let X be its kernel on physical B
inputs supported in the \(w-2\) deleted lanes. For each
lane s, its physical column projection of X is killed as
a bilinear map after quotient when A is supported on s.
The same pivot-coordinate argument above bounds that
projection dimension by h/D. Sum over the \(w-2\) lane
projections to bound \(\dim X\), since their joint projection
is injective. Choose that many term factors independent
modulo the retained B factor space and quotient them out,
preserving the exact width-two restriction. Add the width-two
bound, losing \((w-2)h/D\) in the lift. This is (Q),
including when some graph columns are isolated in the
requested output mask after deletion.

## 4. Replay and scope

The same exact controls in
[the Schur output-loss replay](RR-AFFINE-SCHUR-RANK-LOWER-REPLAY.json)
exercise a nonzero quotient skew x-kernel and physical
encoding rank loss; the [regular final replay](RR-REGULAR-SCHUR-FULL-LANE-LOWER-REPLAY.json)
checks productive block projection and inactive-index
cancellation. A joint quotient-and-block proof is needed
for (Q) and is furnished above; no finite replay is a
calculation of optimum rank. The rigorous baseline when
each remaining degree is still high is the dense
Vandermonde restriction, which is not the present arbitrary
output quotient. This robustness is about exact bilinear
cost, not about adversarial erasure reconstruction or
cryptographic use.
