# Necessity of the work and traffic budgets

This appendix proves the lower half of (1) in the
[main note](README.md), conditional on the cited late-2026
spectral results. It allows arbitrary fixed formal field-arithmetic
tapes, with recomputation and division. It does not impose the
signed recursive compiler on a competing algorithm.

## 1. Cutting one trace at several capacities

At interface \(j\), collapse stores \(j,\ldots,s\) into one fast
store of capacity \(O(N^{\mu_j})\). Expanding each crossing line
into its word transfers gives a two-level plan with word budget
\(\gamma_j=\eta_j+\beta_j\), without changing the trace. Write
\(M_j=\Theta(N^{\mu_j})\) and \(Q_j\le N^{\gamma_j+o(1)}\).
For this word-model lower we may replace \(\gamma_j\) by the minimum
of the budgets for \(k\ge j\), since a larger cache can use the
same word plan as a smaller one. The resulting \(\gamma_j\) and
\(\kappa_j=\gamma_j-\mu_j\) are nondecreasing. All budgets of (1)
will then hold for the original \(\gamma_j\) too.

Put all transfer plans on the trace in a common total order,
preserving their individual order within each gap between gates.
Cut after each \(M_1\)th transfer of plan 1, then refine every
interval by the \(M_2\)-transfer rule of plan 2, and so forth.
Each level-\(j\) interval has at most \(2M_j\) incoming and \(2M_j\)
outgoing words: the outside versions used inside and inside
versions used outside must have been resident or transferred.
Versions of a C or lender address are treated just like other
values. The total number of level-\(j\) intervals is at most
\(\sum_{i\le j}(1+O(Q_i/M_i))\le N^{\kappa_j+o(1)}\).

Fix a common generic basepoint where any denominators are nonzero.
Give the two true operands independent first-order perturbations
\(xU,yV\) with \(x^2=y^2=0\). The coefficient of \(xy\) of the
final target is \(UV\), even though the original \(C\) and the
lender initially contain arbitrary values. At an interval, regard
its incoming first-order \(x\) and \(y\) components as independent
vectors. The outgoing mixed components are the sum of a bilinear
tensor on these first-order inputs and a linear map of its
incoming \(xy\) components. Thus an interval tensor has all
three mode sizes at most \(2M_j\).

If an interval is split into children, its bilinear tensor is a
linear restriction of their direct sum. The reason is that
first-order propagation is linear and depends only on the
particular first-order input bank. Each child's fresh mixed
component is a bilinear source, and earlier mixed components can
only propagate linearly into the target. At a multiplication gate
the fresh source is \(u_xv_y+u_yv_x\); at division by \(v\) it is
\(-v_0^{-2}(u_xv_y+u_yv_x)+2u_0v_0^{-3}v_xv_y\).
Each has rank at most three; additions do not add fresh sources.
Make these gates terminal children. There are at most \(N^{\tau+o(1)}\)
terminal children. Outputs or linear maps that pass through a cut
without any mixed source do not need terminal tensors.

These statements are finite polynomial tensor-cover identities,
including the rank-three decompositions. For a fixed size, their
finitely many coefficients live in a nonzero finitely generated
subring of the coefficient field. Specialize that ring at a
maximal ideal with finite residue field. The unit target tensor,
all cover identities and every format bound survive; no original
arithmetic gate denominator is specialized. This allows use of
the contact tripod over the algebraic closure of a finite field
from [Vassilevska Williams, Lemma 3](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf#page=3),
uniformly for the numerical price estimates below.

## 2. Binned price bounds

Let \(r\ge0\) be the vector of arm lengths. Set
\[
 D(r)=\sum_i r_i-\left(\sum_i 1/r_i\right)^{-1},\qquad
 L_x=\{p\ge0:\;p\cdot r\le xD(r)\text{ for all }r\ge0\}.
\]
Interpret the harmonic term as zero when an arm vanishes. The
contact-tripod theorem gives this shared-label price. The
[convexity of homogeneous tensor prices on fixed rays](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/background.tex#L69-L83)
is the other spectral input. Let \(H_T(r)\) denote the homogeneous
tensor price. On the boundary use limits, or the wire-transport
inequality to extend the estimates there. The value
\(\exp(H_T(r)/D(r))\) is additive on direct sums when the same log
base is used throughout. The target multiplication has normalized
price \(H_{UV}(r)/\log N=v(X)\cdot r\), because each shared physical
index is a two-site wire. The support function of \(L_x\) at \(r\)
is \(xD(r)\): \(D\) is convex and homogeneous, and its nonnegative
subgradients exist by
\[
 \left(\sum_i 1/r_i\right)^{-1}=
 \inf_{\sum_i z_i=1}\sum_i r_i z_i^2,\qquad
 \partial_i D=1-\frac{(\sum_j 1/r_j)^{-2}}{r_i^2}\ge0 .
\]
For a triangle vector \(v(Y)\), the [rectangular price optimization,
Section 4](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf#page=4)
says \(v(Y)\in L_x\) exactly when \(\omega(Y)\le x\).

Suppose a tensor has all sizes at most \(N^m\) and is covered by
at most \(N^x\) child tensors whose normalized prices are bounded
by the support of one convex downset \(E\). Direct-sum additivity
bounds its normalized price by the support of \(E+L_x\).
Transporting its legs from the tripod center also bounds the
price by \(m\sum r_i\). A homogeneous convex price admits a
supporting vector at each positive \(r\). Clip its negative
coordinates to zero: to test membership in \(E+L_x\), apply the
old support inequality in the direction with those coordinates
set to zero. The same clipping respects the mode box. Separation
by nonnegative directions for convex downsets now gives the
bound by the support of \([0,m]^3\cap(E+L_x)\).
At a root with no mode cap, omit the box. A terminal rank-three
tensor is priced by \(L_{\log_N3}\).

Fix a constant bin width \(\epsilon>0\). At each node group its
children by their descendant profiles. For one group form the
partial parent tensor by summing the corresponding partial
child tensors after their child-to-parent restriction maps.
Attach the bin \([N^d,N^{d+\epsilon})\) of the group size as one
new profile component. A parent is the sum of its partial
tensors, and every partial tensor lives in the same parent's
three mode bounds. Start with one terminal profile. At fixed
depth and bin width there are only constantly many profiles.
For any chosen root profile \((d_0,\ldots,d_s)\), the subtree
of contributing original nodes includes at least the product
of the bin lower counts at each depth. No node is counted twice
within this profile. Thus the cumulative lower exponents are
bounded by \(\kappa_j+o(1)\) at level \(j\) and \(\tau+o(1)\)
at the terminals.

Iterating the support rule with the bin upper endpoints shows
that the root partial price is bounded by the support of the
vectors \(\sum_i p_i\) with
\[
 p_i\in L_{\alpha_i},\qquad
 \sum_{i\ge j}p_i\le(\mu_j+o(1))\mathbf1,\qquad
 \alpha_i=d_i+\epsilon+o(1).
\]
The condition uses the original mode bounds of the partial sums.
Take the union of these sets for all nonnegative \(\alpha_i\)
with the corresponding cumulative bounds. This union is convex:
it is a projection of jointly convex constraints, because the
inequalities defining \(L_{\alpha_i}\) are linear in \(p_i,\alpha_i\).
It is a compact downset. Summing the constantly many root profiles
costs \(o(1)\) in normalized log price. Taking \(N\to\infty\) followed
by \(\epsilon\downarrow0\) gives the same compact region with exact
cumulative bounds \(\kappa_j,\tau\) and exact boxes. The target
\(v(X)\) is bounded by its support in every nonnegative direction,
hence lies in this region. A separator with a negative coefficient
can always clip that coefficient without reducing the separation
of a nonnegative vector from a downset.

## 3. Repair the mode vectors

The decomposition so far consists of nonnegative \(p_i\), not
necessarily triangle vectors. Here is the repair that preserves
all suffix boxes and each \(L_{\alpha_i}\).

At one level let the current outside layer \(p_i\) and its tail
aggregate \(P=\sum_{l>i}p_l\) have triangular total. If the tail
has defect \(d=P_u-P_v-P_w>0\), take \(d\) from the outside
layer's \(v,w\) coordinates and add it inside the tail on those
same coordinates. Triangularity of the total supplies enough.
If the outside layer is already triangular, its \(u\) coordinate
\(b\) is unchanged and the two opposing coordinates' new sum \(L\)
is at least \(b\). Each original opposing cap is at least
\((L-b)/2\), and their sum is at least \(L\). Choose the decrements
to leave their absolute difference at most \(b\).

Distribute tail increases outermost deficient layer first. A layer
receives at most its positive defect along \(u\), so its increased
vector lies below a degenerate triangle with largest mode its
unchanged \(u\) coordinate. This coordinate is at most its
\(\alpha_l\), by the axis inequality for \(L_{\alpha_l}\).
A degenerate triangle is the mode vector of a zero-wire
multiplication; its exponent is its largest mode. Each increased
layer therefore stays in \(L_{\alpha_l}\).
Any deeper suffix that receives increases has already used up
the earlier positive defect capacities. Its remaining increment
is at most its own signed defect. Its two opposed coordinates
sum to at most its unchanged \(u\) coordinate, which fits its
box. Suffixes not receiving increases already fit.

The tail aggregate is now triangular. If the outside layer
still violates its triangle condition, repair it by taking the
needed opposing mass from the triangular tail. Use the same
two-coordinate interval to preserve the tail's triangularity;
perform the decreases in any layers that contain those
coordinates. All tail suffix boxes and \(L_{\alpha_l}\) are
downward closed. The outside layer stays in its own set by the
degenerate-triangle argument. Induct inside the triangular tail
without changing its total.

Finally invert \(v\) on every triangle vector to obtain
\(X_i\ge0\). They sum to \(X\), their \(\omega(X_i)\le\alpha_i\),
and their suffix modes meet all cache capacities. This gives
(1) from the cumulative budgets and the compulsory I/O floor.
