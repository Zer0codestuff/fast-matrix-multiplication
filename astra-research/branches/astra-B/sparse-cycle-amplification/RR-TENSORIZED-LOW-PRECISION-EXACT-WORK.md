# Low-precision tensorized private degeneration gives exact wider masked work

**Candidate; this is a full-work statement, NOT leading exact rank.**
For \(Q=p^m\) with \(p=2,3\) the label prime (all sufficiently
large degrees), the literal affine-incidence masked product of width
\[
  w\le Q^{1/26500}\ (p=2),\qquad w\le Q^{1/33000}\ (p=3)
\]
has an **exact** circuit over every associative unital data ring using
\(O(Q^3\operatorname{polylog}Q)\) total scalar operations, counting
all additions, fixed scales and ordered data products. Here products
may also cost a polylog factor; we do **not** get a leading-one
paired product count in the data ring at these widths. The older
[signed steering compiler](RR-ASYMMETRIC-STEERING-ALL-DEGREE-COMPILER.md)
has that stronger product coefficient at smaller widths. No claim
about circuit setup, word time/bit costs, full dense multiplication or
computing with a numerical small t.

## 1. Tensorize inside ONE physical matching, not the physical mask

Take the width/role parameters below and use the exact audited
small-right-steer chart. An actual matching size is \(k=p^d\), where
\(d\) is linear in \(m\). Split its additive index digits into s
near-equal blocks, for example choose
\(\ell_0=\lceil A\log_p\log Q\rceil\), \(s=\lceil d/\ell_0\rceil\)
and distribute the d digits with size \(\ell_j\in\{\lfloor d/s\rfloor,
\lceil d/s\rceil\}\).
Then \(n_j=p^{\ell_j}=\Theta((\log Q)^A)\) and \(\prod n_j=k\).
Choose a constant \(\beta<1\) (e.g. .99 at both prices here),
and \(b_j=\lceil n_j^\beta\rceil\) lanes in block j, with zero padding
to \(\prod b_j\) from physical w (which is smaller with fixed
exponent slack). The tuple encodings of positions and lanes are
fixed before seeing data, not separate masks or new outputs.

In each digit block use
[the optimal private border polynomial packing](MULTILANE-PRIVATE-BORDER-ALL-WIDTHS-OPTIMUM.md)
with \(n_j,b_j\), \(r_j=n_j+b_j-1\) and local \(L_j\) as in
that proof. Tensorize its **fixed pre/post maps** over the s
blocks, using the **same central t**. An evaluation gate is one
tuple of local nodes, \(r=\prod r_j\) of them per physical
matching. Since \(s=O(\log Q/\log\log Q)\) and
\(\sum b_j/n_j=O(s(\log Q)^{-A(1-\beta)})=o(1)\) with fixed
\(A(1-\beta)>1\), we have \(r=k(1+o(1))\).
This is a count in an auxiliary polynomial algebra, not the
base-ring paired product count. Even one-sided chart output
dimensions will therefore not increase by a power of Q.

For a matched physical position, no crossed term remains after
literal bank correction. Its decoded coefficient (before
specializing t) is the product of the one-block coefficient
functions for its two lane tuples, because the coefficient
encodings and fixed maps factor on digit indices. Each one-block
diagonal contribution is regular, tends to 1 precisely at
equal lanes of the requested position, and otherwise tends to
zero. Thus same-t tensorization is legitimate: a sum of the
one-block nonnegative valuations is zero precisely when each
valuation is zero (a zero polynomial contribution vanishes).
There is no use of low-border-rank splitting of different physical
operators or use of the vector-mask powers defeated by prior art.

## 2. A finite polynomial precision implements the limit exactly

Choose local evaluation nodes \(t^{L_j+h}\), \(h=0,\ldots,r_j-1\).
Each A factor exponent at a node is
\((L_j+h)(i+\ell)-i^2-2i\ell\ge0\), since \(L_j>2(n_j-1)\)
and \(i^2+2i\ell\le2(n_j-1)(i+\ell)\); B is visibly
nonnegative as well (the minimum n=1 case can be skipped).
Thus evaluation factors have no poles. The local decoder
weights, including the score \(t^{a^2}\), are coefficient
entries of the Lagrange basis at those nodes. A denominator
has form \(\pm t^\nu\prod(1-t^h)\), \(h\ge1\),
with \(\nu\le C_j=(r_j-1)(L_j+r_j)\).
Multiplying the entire local decoder by \(t^{C_j}\) clears all
poles and leaves power series with integer coefficients.
No division by a data integer is needed: the residual factors
\((1-t^h)^{-1}\) are geometric series, fixed before data.
Set \(B=\sum_j C_j=\operatorname{polylog}Q\).
All A/B evaluation maps, actual product gates, crossed corrections,
and scaled decoder may therefore be applied over the finite central
algebra \(R[t]/(t^{B+1})\). After its crossed terms are removed,
the decoded correct coefficient is exactly the \(t^B\) coefficient
after all scaled local decoders. Lower orders vanish by §1, and
higher orders cannot affect this coefficient. This is exact over
every associative unital base ring R. It is not evaluating t at
a point nor dividing by t at runtime.

Apply the fixed scaled local \(r_j\times r_j\) interpolation
matrices, optionally retaining only the \(n_j\) rows used after
each axis. Even their schoolbook application along coefficient
grid slices costs \(O(r\sum_j r_j)\) auxiliary scalar-linear
operations per packet, so with \(Q^3/k\) packets this is
\(O(Q^3\operatorname{polylog}Q)\). Each auxiliary ring
operation has base-ring cost \(O((B+1)^2)\) by literal
polynomial addition/convolution; for fixed scales the factor
polynomial is fixed and only one input varies. Actual evaluation
multiplications preserve the original order in every coefficient
convolution, but may use many ordered base data products. This
is why the theorem does not retain a leading-one exact count.

## 3. Chart all expensive operations over the same finite algebra

For each private gate at a canonical matching center, encode its
tensor-node tuple as an additional template row. There are exactly
\(|M||X|\,r/k=O(|M||X|)\) rows across types and canonical
representative \(x_c\)'s. Pre-product factor coefficient
polynomials depend only on this template row, the relative position
u and the lane. The original signed steering A/B coordinate
formulas are unchanged (in B keep the *output* H and put
the abscissa dependence into the chirp). Thus its two fixed
convolution matrices on \(\mathcal H=\ker\pi\times K\) have
inner dimensions \(|M|w,|X|w\), and the same outer dimensions.

At each gate the crossing between two distinct positions \(u,v\)
has one fixed polynomial coefficient per **literal ordered lane
monomial**. Its physical address is exactly the same e/type/
local-abscissa/relative-H,β-shift formula as in the trace compiler's
gate-correction stage, but now the keys are ordinary lane pairs,
not trace labels. Hence use the same fixed convolution facility
for bank correction BEFORE any interpolation, with the original
charged \(w^2\) binary/ternary signed ledger. Every bank data
value itself is one direct ordered product of the two literal
base data inputs. Its routed coefficient is a precomputed
polynomial over the auxiliary truncated algebra. C948 is a
linear integer-coefficient compiler over an arbitrary coefficient
ring, thus specializes directly over this algebra for each
fixed polynomial kernel (equivalently all constants belong to its
central scalar algebra). When simulating the C948 stages no product
of auxiliary data values is introduced by this fixed coefficient
step. Total chart work is still \(O(Q^3\operatorname{polylog}Q)\)
after polynomial-degree overhead.

Use the same chart role rate, \(\theta,\xi\) and controls as the
audited all-degree signed theorem: \(F=4000\) binary or \(30000\)
ternary. In the binary case set \(d=.21n+O(1)\) even and
\(\alpha=1/26500\); ternary \(d=.216n+O(1)\) even and
\(\alpha=1/33000\). Then \(\alpha<.99\,d/m\) with strict
asymptotic slack and the same \(n\) supply as before. The binary
bank saving from the systematic code is
\[
 [\log_2(32/17)-.21(\log_2(32/17)+\log_2(9/8))](.74/4000)-2\alpha;
\]
it is \(>.000051\), while the cutoff loss is \(<.0000483\).
The ternary saving
\((\log_3(81/29)-.216)(4.3/30000)-2\alpha\)
is \(>.000044\), vs loss \(<.0000405\).
The other chart inner exponents are only \(\theta+\alpha\)
and \(\xi+\alpha\); both stay strictly thin, as before.
All amplification is inside each local matching (not a
Cartesian power of the sparse graph). Nearest primary prior
comparisons inherit the signed steering theorem's §5.
No publication.


Finite replay in `replay_rr_tensorized_low_precision.py` over
M₂(Z/2), M₂(Z/6), M₂(Z/15). It uses the actual finite truncation
and unit geometric-series inverses, with two or three digit axes,
explicit paid literal banks, and checks each corrected evaluation
series and the final exact-base output. The finite checker uses
the direct fixed template (not C948's asymptotic runtime), and
includes composite moduli where a label prime can be a nonunit.
