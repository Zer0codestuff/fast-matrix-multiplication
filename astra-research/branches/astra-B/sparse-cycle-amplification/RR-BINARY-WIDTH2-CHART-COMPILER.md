# Width two on the binary affine mask: equivariance without reanchoring

For every sufficiently large \(Q=2^m\) (all degrees),
the one-coordinate \(Q^3\)-incidence graph \(y=ax+b\) at
width two has an exact circuit with
\[
  Q^3+O(Q^{3-.0052})\quad\text{ordered data-times-data products},
  \qquad O_h\bigl(Q^3(\log Q)^c\bigr)\quad\text{total scalar work}.
\]
It holds over every field and every unital associative data ring
with 2 invertible (\(c=1\)), or of fixed positive characteristic h
(\(c=\max(1,v_2(h)+1)\)). The previously proved product count
still holds more generally; for mixed characteristic with 2 a
nonunit we make no complete scalar-cost claim. The circuit is
nonuniform in the fixed mask/coefficients. Neither label field
multiplication nor branch-specific preprocessing is charged as
online data work. The data operations counted include linear work
and fixed central scaling, not integer bit cost.

The [odd-label compiler](RR-WIDTH2-LINEAR-COMPILER.md) used
literal reanchoring within each match. Its symmetric \(v^2/2\)
formula cannot be read in binary. The binary polar *does not*
in general reanchor. Instead a choice of quotient representatives
makes a sufficiently large subgroup of physical motions preserve
the **same relative polar label**. Separate normalization by slope
classes costs no repeated outputs and keeps the matrix width inside
the required asymmetric dense region.

## 1. Binary steering and a common subgroup of chart translations

Use [ordinary divisors](RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md)
§§1–2 and the
[polar bank](RR-COUPLED-BANK-AND-BINARY-POLAR-INTERCEPT.md)
§§2–3 with the fixed product palette. Use a smaller subset
\(n=\lfloor.012m\rfloor\) of the audited binary degree-four
place supply, keeping the previous first genus above \(m/24.1\).
Codimension and Riemann–Roch side-profit hypotheses only improve
when fewer places are used. Thus \(\pi:K\twoheadrightarrow
M=\mathbb F_2^G\), \(G=4n\), and the fibre and code setup
work unchanged. Let d be the largest even integer \(\le .435n\),
and \(V\le K=\mathbb F_Q\) the lifted d-dimensional systematic
code. For each type \(t=\pi(x)-\pi(a)\), pick nonzero \(s_t,r_t\)
from its common fibre, \(u_t=s_tr_t\) in the constant palette,
so that \(\pi(s_tv)=\pi(r_tv)\) for \(v\in V\).
Use the established binary polar \(q(v)=\sum_{i<j} v_iv_je_ie_j\)
in the same ordered systematic lifted basis.

Choose a subspace \(P_0\le K\) of codimension \(J=G+d+2\)
such that \(P_0\) meets none of \(s_tV\) and \(r_tV\) nontrivially.
Indeed at most \(2\cdot 2^G(2^d-1)\) nonzero vectors are forbidden,
and a random \(J\)-row binary linear map kills each with
probability \(2^{-J}\). Their expected hits are \(<1/2\).
If this map lacks full rank, extend the row space to dimension J;
its kernel remains safe. One may use finite exhaustive selection,
or conditional expected hits column by column. The choice is made
once, jointly for all types and both sides.

Put \(F_0=\{(a,x):\pi(x-a)=0\}\) and
\(W_*=(P_0\times P_0)\cap F_0\).
For a type \(t\), the slope-direction graph
\(\Delta_t=\{(s_tv,r_tv):v\in V\}\) lies in \(F_0\) and
\(\Delta_t\cap W_*=0\). Extend a basis of \(W_*\) to choose
a complement \(W_t\) of \(\Delta_t\) in \(F_0\).
Use an affine translate of \(W_t\) as representative set for
type-t slope quotients. The actual match of centre \((a_0,x_0,\beta)\)
is the set of
\[
 (a_v,x_v,b_v)=
 (a_0+s_tv,\ x_0+r_tv,\ \beta-s_tx_0 v+u_tq(v))
 \quad(v\in V).                                           \tag{B1}
\]
Every slope pair has a unique centre slope pair and v.
For that pair \(\beta\mapsto b_v\) is bijective, so these are
exactly \(Q^3/2^d\) disjoint matches of size \(2^d\), with no
duplicated physical endpoints inside any match. The existing
polar offset/types count applies to every such choice of centres;
no reanchoring is required in that count.

Use the width-two tape identity (2) from the odd-label note.
Its two banks have literally the same anchored linear forms
and each has at most \(O(Q^3(9/8)^d(17/32)^{n-d})\) keys:
for each nonzero systematic index z the bound has
\(2^{\mathrm{wt}(z)}\) polar offsets, \(16^{-\mathrm{wt}(z)}\)
type fraction from these coordinates, and expected
\((17/32)^{n-d}\) on parity roles. Constant palette size is
absorbed. Use the same invariant type/offset superset as before,
not a randomly selected non-invariant list of occupied keys.
The bank saving exponent is
\[
 \eta_B=.012\bigl[\log_2(32/17)
           -.435(\log_2(32/17)+\log_2(9/8))\bigr]>.0052999 .
\]
This numerical inequality means \(>.0052999\), not \(>.0053\).
The shared product saving is \(.012(.435)=.00522\); the
private ones are exactly \(Q^3\). All tape inputs and sums can
be made in \(O(Q^3)\) additions.

## 2. Motion and both physical stabilizers

Use \(U(A,X,B)\) from the odd-label proof:
\[
 (a,b)\mapsto(a+A,b-Xa+B),\quad
 (x,y)\mapsto(x+X,y+Ax+AX+B).
\]
On every physical pair it preserves \(e=y-ax-b\), and it
preserves the type if \(\pi(A)=\pi(X)\). Suppose furthermore
\(A,X\in P_0\). The representative slope pair then moves
within its chosen affine translate of \(W_t\), since
\((A,X)\in W_*\). Thus its relative **v is unchanged**, unlike
an attempted arbitrary reanchoring in the match. For every v
the new intercept in (B1) is
\[
      (\beta-Xa_0+B)-s_t(x_0+X)v+u_tq(v).
\]
This proves literal equivariance of every actual match, and
its anchored correction lists, under the small group. In
particular it accounts for the polar term with no forbidden
use of characteristic-odd labels.

Set \(P=P_0\cap\ker\pi\). For the left bank separate slopes a
by cosets of \(P_0\); for each class choose its base physical
line \((\bar a,0)\). For other line \(i=(a,b)\) in that
class put \(A=X=a-\bar a\), \(B=b+X\bar a\). It sends the base
to i and obeys the small motion conditions. On the base line
\(U(0,h,h\bar a)\) with \(h\in P\) fixes the line and acts
freely on opposite endpoints by abscissa translation. Its
orbits determine all normalized outputs (one \(P\)-orbit per
abscissa coset), and separately the bank pairs (each uniquely
specified by opposite abscissa coset and residual e).
This stabilization uses the intercept \(h\bar a\) even though
the base line's intercept itself is zero.

On the right use the point class \(x\bmod P_0\) and base
\((\bar x,0)\). For \(i=(x,y)\) take \(A=X=x-\bar x\),
\(B=y-A\bar x-AX\). The subgroup \(U(h,0,-h\bar x)\),
\(h\in P\), fixes the base point and acts freely on opposite
slopes by translation. Again each bank orbit is specified by
slope coset and residual. Thus each side separately has an
ordinary convolution on P for each base class, with common
fixed kernels across its \(Q|P_0|\) physical anchors. At a
normalized output representative, count the uses of every
offset of every normalized bank orbit; moving the output
by h translates that list by h. This is exactly (4) of the
odd-label proof, now with separate base-class kernels.
Counting both classes and subgroup orbits reconstructs each
physical output exactly once.

## 3. Dense width inequality, ring scope and replay

Put \(a=\operatorname{codim}(P)/m\), \(b=2-J/m\).
A base class frequency block has output rows \(Q/|P|=Q^a\)
and data columns \(Q|P_0|=Q^b\). Each bank has
\(O(Q^{3-\eta_B})\) literal keys. The type/offset superset is
invariant under all type-preserving motions, and those are
transitive on physical lines and on points separately.
Thus even though the **match** is only equivariant under
the small group, the bank's per-anchor count is
\(O(Q^{1-\eta_B})\) in every class. Dividing by the free
orbit size \(|P|\) gives the inner length
\(R=O(Q^{a-\eta_B})\), uniformly in every class and dimension
of the intersection. Now \(a\le .10122+O(1/m)\),
\(b=1.94678+O(1/m)\), and a lower bound for a is \(J/m\).
The loss to the thin cutoff is bounded uniformly:
\[
 a - \frac{ab}{a+b}=\frac{a^2}{a+b}
 \le .0050027+o(1)<\eta_B .
\]
Consequently the published integral asymmetric dense theorem
used in the odd-label proof applies to every fixed spectral
kernel matrix times the varying bank matrix. This leaves a
positive fixed margin, so padding and rounding are harmless.
Fixed matrices add only linear operations. Multiply work per
frequency by \(|P|\) and by the \(Q/|P_0|\) base classes:
\(Q^{a+b}|P|\,Q/|P_0|=Q^3\). With 2 invertible,
Walsh transforms over the group P complete the linear ledger
in \(O(Q^3\log Q)\) work, including inverse/output transforms.

When \(2^r\) annihilates the data module, use the primary
correction of [the ternary note](RR-WIDTH2-PRIMARY-CONVOLUTION.md)
with the simplifications specific to P being binary:
\(x_i=g_i-1\) satisfies \(x_i^2=-2x_i\);
the overflow set J has at least one factor 2 per coordinate
and only \(|J|<r\) need be enumerated. The complement uses
Boolean ranked zeta and Möbius with no factorials; pairs of
subset slots whose union covers the target have to be disjoint
when their total rank equals the target rank. At each grid
point and rank pair, multiply the same fixed-by-varying thin
matrix call; the total is \(O_r(Q^3(\log Q)^{r+1})\).
The two basis transforms are separable integral triangular
ones. For a fixed mixed characteristic \(h=2^r h'\) with
\(h'\) odd, apply CRT splitting to the *already evaluated*
bank values and run these two **linear** corrections. The
ordered products are evaluated once in the original ring.

Replays:
- `python3 replay_rr_binary_width2_chart_compiler.py`:
  labels GF(16), two different pairs of steerings, four slope
  classes, nontrivial polar, data \(M_2(\mathbb F_5)\).
  Verified exact transported route keys on 24,576 bank uses,
  8,192 correction outputs, and every one of 4,096 requested
  ordered outputs. It also explicitly finds a type-preserving
  motion outside \(P_0\times P_0\) that fails to preserve the
  chosen charts, falsifying the unjustified larger symmetry.
- `python3 replay_rr_binary_primary_convolution.py`:
  1,005 independent fixed-by-varying cyclic-group coefficients
  moduli 2, 4, 8, 32, ranks 0–5, proven equal to direct xor
  convolution. No finite replay is a numerical efficiency claim.

## 4. Scope of the delta

The polynomial product saving is the distinction from a
polylog-size tape with its immediate direct polylog work.
The target family is a literal one-coordinate affine mask with
binary labels, not the ternary graph, which has different size
and incidences. Existing dense multiplication applied on the
physical vertices asks for \(Q^4\) outputs; complete rectangles
wholly in the one-shot affine mask are stars. The independently
audited odd-label comparison with dense, selected-entry
[AVW](https://arxiv.org/abs/2610.06783)/
[KL](https://arxiv.org/abs/2610.15663), and output-sparse
approaches applies unchanged one label characteristic over.
This note does not improve the prior rank-only exponent in w,
does not establish comprehensive priority, and makes no
near-output arithmetic claim at polynomially growing width.
