# Binary all-degree strict-linear parameter refinement (independent delta)

This strengthens the already audited binary S-unit theorem numerically
without changing the local incidence tensor. The extra steps below
are (i) aggregate the count of distinct realized types rather than
testing one specified type at a time; (ii) compile the shared
matching decoder separately, so only the bank deficit enters the
large tile decoder cutoff. **Proposed refined scope**:
all sufficiently large \(Q=2^m\) (all degrees),
\(w\le Q^{10^{-8}}\), leading products
\(Q^3+O(Q^{3-8\cdot10^{-10}})\) and strict \(O(Q^3)\) scalar
operations over all associative unital data rings. Keep the older
audited \(10^{-10}\) width result separate until the delta is audited.

## 1. Aggregate moment limited to the seven even relations

Use degree-32 supply places and the same refined tower, now with
\(N=20g\) pool places, \(R=1980g\) fresh options. The same
divisor-class argument produces a nonconstant unit set of cardinal
\(L\ge 2^{17.45g-O(\log g)}\), since
\((1+\sqrt2)^2<2^{2.55}\). Use \(n=\lfloor8.65g\rfloor\) roles.
Let \(Z_t\) count units accepted with projected inverse type t, and
let \(T=\{t:Z_t>0\}\). A given s is accepted with *some* type
when one linear condition per role holds, so
\(\mathbb E\sum_t Z_t\ge L 2^{-n}\). Counting distinct realized types
with Cauchy–Schwarz over choices and over types gives
\[
  \mathbb E |T|\ \ge\ 
  \frac{(\mathbb E \sum_t Z_t)^2}{\mathbb E \sum_t Z_t^2}.
\]

For pair same-type acceptance at a single role, the condition is
that all four projected residues agree, not that they equal a
specified bit. Thus the functional must annihilate the images of
the **three-dimensional even-coefficient subspace** of the
four formal functions \(s,1/s,s',1/s'\). Generic probability is
\(2^{-3}\); possible inflation is the number of linear dependencies
in that even subspace, including zero. For a globally independent
pair there are only seven nonzero even relations. The sum of their
numbers of exceptional degree-32 places is at most \(5N\):
* \(s+1/s\) vanishes (at regular nonzero roles) only at \(s=1\);
  the latter equation uses pole divisor \(D_0\), hence at most
  \(N/2\) places. The same applies to \(s'+1/s'\).
* \(s+s'\) and \(1/s+1/s'\) have the same zeros in this locus,
  counted by \(s+s'\) with common pole divisor \(D_0\).
  Each costs at most \(N/2\).
* \(s+1/s'\) and \(s'+1/s\) both correspond to \(ss'=1\),
  with pole divisor \(2D_0\), so each costs at most N.
* The four-function sum has its poles bounded by \(\mathcal U\),
  and hence at most N role zeros. It is not identically zero for
  the globally independent pairs under consideration.

So even with sequential conditioning and distinct roles, their
same-type pair probability is at most
\(2^{-3n}(1+5N/(R-n))^n\).
There are at most \(O(L)\) globally dependent pairs as in the
original paper. On any such pair we may bound by the
single-unit acceptance probability, at most
\(2^{-n}(1+N/(2(R-n)))^n\); its inflation only occurs at
zeros of \(s-1\). Inserting these upper estimates gives
\[
 \mathbb E|T|\ \ge\
 \frac{2^n}{(1+5N/(R-n))^n+
             O(2^{2n}L^{-1}(1+N/(2(R-n)))^n)}.
\]
At the listed constants the second term is
\(2^{(17.3-17.45+8.65\log_2(1+10/1971.35))g+O(\log g)}
=o(1)\). Also
\(\log_2(1+100/1971.35)<.0717\) and
\(H_2(.34)<.9251<1-.0717\).
Thus the same Sauer–Shelah argument retains
\(n'=\lfloor .34n\rfloor\ge2.94g-O(1)\) active roles
with every projected inverse type realized. Nothing else
in the inverse-function construction changes.

## 2. Wider fixed range using distinct shared and bank decoders

Take \(F=8\cdot10^6\) in the genus overshoot, so
\(g\in[m/F,2.1m/F]\). With the same local spaces
\(A=L(D_0+B),X=L(\mathcal U+B),C=L(D_0+\mathcal U+2B)\),
\(B=(32 n'+2g)P_\infty\), their total dimension satisfies
\[
       q\le 3(32)(20)g+4(32)n'+5g+3<2310g.
\]
Use the even systematic rate \(d/n'\to .085\) and
\(w\le 2^{.04n'}\). The audited offset count and generator
argument give band ratio at most
\[
    w^2(2^d-1)(3/4)^{n'-d}
    < 2^{-.21n'},
\]
because \(.08+.085+.915\log_2(3/4)<-.214\).
The shared ratio is \(O(2^{-.0025 n'})\), the budget
\(.085/2-.04>0\). Combined product overhead has the latter
exponent, which is at least \(8\cdot10^{-10}m\) for large m.
The supported width exponent is at least \(.04\cdot2.94/F
>10^{-8}\). All private products are still one per physical output.

Use the same two input transformations, and apply the tile decoder
**only to literal bank products**. Cutoff loss
\(q^2/(3m) < .468g\) while the bank log deficit
\(>.21n'\ge .617g-O(1)\). Input maps enjoy the larger
fixed margins as before. The remaining shared decoder applies the
same \(k\times(w-1)\sqrt{k}\) linear map separately to every matching
(column count \(Q^3/k\)). Here the cutoff loss
\(d^2/(3m) <10^{-8}g\) whereas the share deficit
\(>.0024n'\) for large m. All respective normalized strict gaps
and outside aspects remain in fixed compact intervals as in the
earlier output-linear work, so the primary thin theorem gives
\(O(Q^3)\) operations for the extra shared decoder as well as
each original linear stage. No arithmetic data coefficients
change, no additional paired products arise from this routing,
and the two prior audits still apply to the geometric/tape stages.

This is a numerical refinement of the same all-degree theorem,
not a new mask or a new metric. No announcement of the narrower
or wider constants is prescribed here.
