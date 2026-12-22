# C918 · Three-copy degeneration makes the intrinsic affine-mask width ceiling < .77

Let $T_{Q,w}$ be the affine incidence masked multiplication tensor of C910
over any data coefficient field, with label field of order Q. Write
$\alpha=\log_Q w$. For every fixed $\beta>\alpha_*$ where
$$
  \alpha_* \text{ is the unique root in }(3/4,7/9)
     \text{ of } a^4+8a^3+2a^2-8a+1=0,
$$
the sequence $w=\lfloor Q^\beta\rfloor$ forces asymptotic rank at least
$\Omega(Q^{3+\epsilon})$ for some $\epsilon>0$. Thus neither ordinary nor
border rank can have leading $Q^3$ there. Using only the square theorem
$\omega_F=9/4$ already proves the same statement for $\beta>7/9$.
The stronger rectangular result uses
[Vassilevska Williams, tight rectangular exponents](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf).
This supersedes C916's $.933\ldots$ intrinsic ceiling. It does not claim
that the largest currently constructed width or any other width below
$\alpha_*$ is optimal, and is not a new dense exponent theorem.

## Variable role, visible centers, and elimination of ghost blocks

A single copy of $T_{Q,w}$ has site roles L (physical line), P
(physical point) and E (edge output containing both physical labels).
The lane of width w is a common index between L and P. Select stars
by centering at P: fix one physical point $P=(x,y)$, leaving its
$Q$ neighboring L's as free values visible also at E. The resulting
local trilinear tensor is the product of a Q-wire between L,E
and a w-wire between L,P. This statement concerns a single fixed
center, not a simultaneous direct sum over all centers.

Take three copies, possibly permuting modes independently in each,
so that L occurs at site i in copy i, for $i=1,2,3$. Thus site i sees
only the variable physical line for copy i; in the other two copies
it is P or E and recovers the full center point. Regard the abscissa x
of each center as an integer key $k_i\in\{0,\ldots,Q-1\}$ under an
arbitrary fixed bijection (not label-field addition). Choose an
integer $s$ for which the plane $k_1+k_2+k_3=s$ contains at least
$Q^3/(3Q-2)>Q^2/3$ key triples; this is pigeonhole over the possible
integer sums. For each such triple allow independently all three
ordinates, yielding $N>Q^5/3$ centers.

For two such center tuples to share a site i variable, their physical
centers in the other two copies must be equal, since site i recovers
them. The integer parity constraint then implies that the remaining
two abscissae are equal. Different remaining ordinates, on the same
vertical line, cannot have a common nonvertical incident line.
Therefore distinct chosen tuples have disjoint local variables at
each of the three sites.

**Coordinate deletion alone is not justified in this three-copy
construction.** A monomial at an unselected center tuple may have
its three individual variables lying in different selected blocks.
To remove these ghost terms, perform an explicit Laurent monomial
degeneration, by weighting each local variable at site i with a
monomial in a formal parameter t depending only on the two center
keys visible to it. Integer weights can be chosen as
$$
\begin{aligned}
  W_1(k_2,k_3)&=k_2^2+2k_2k_3-2s k_2+s^2,\\
  W_2(k_1,k_3)&=k_3^2+2k_1k_3-2s k_3,\\
  W_3(k_1,k_2)&=k_1^2+2k_1k_2-2s k_1 .
\end{aligned}
$$
Replace a basis variable at site i by $t^{W_i}$ times itself. The
weights here are integer *exponents*, even in coefficient
characteristic two; no field coefficients of 2 are being tested.
Every original monomial receives nonnegative total exponent
$(k_1+k_2+k_3-s)^2$. Its constant coefficient is therefore precisely
the terms with a selected tuple. Negative individual $W_i$ do not
matter for a Laurent degeneration; if desired a constant may be
added to all local weights and the leading coefficient extracted.
The leading tensor is exactly the direct sum of the N blocks just
proved disjoint.

Over the algebraic closure asymptotic rank is monotone under such
a degeneration: coefficient extraction on a tensor power costs
only a polynomial factor in its power, by one-variable interpolation
over the infinite field. The exponent windows are finite once Q,w
are fixed. This lower over the closure also bounds rank and asymptotic
rank over the original data field. It bounds border rank there and
over the closure by the usual same coefficient extraction argument.
Strassen's spectral characterization gives additivity for N
**identical** direct summands as in C916, without an assertion of
ordinary direct-sum rank additivity.

## Cyclic and transitive layouts

Each row below gives (Q-wire, w-wire) for a single copy. The two
wires meet at the L site; the other endpoint of the Q-wire is E,
and the other endpoint of the w-wire is P.

- **Cyclic:** $(12,13),(23,12),(13,23)$. Each site is L in
  exactly its numbered copy, and every pair receives one wire of
  each size. Each direct-sum block is $\langle Qw,Qw,Qw\rangle$.
  Thus, via three copies and the square exponent $9/4$,
  $$\widetilde R(T_{Q,w})\ge 3^{-1/3}Q^{\,5/3+(3/4)(1+\alpha)}.$$
  The exponent exceeds 3 precisely for $\alpha>7/9$.
- **Transitive:** $(12,13),(12,23),(13,23)$. Again L appears
  at site i in copy i, but the pairwise wire sizes are
  $Q^2,Qw,w^2$. The dense block is
  $\langle Q^2,Qw,w^2\rangle$ up to permutation. For
  $3/4\le\alpha\le1$ the logs $(2,1+\alpha,2\alpha)$ are in the
  curved regime of the tight rectangular theorem: indeed
  $2\alpha>2(1+\alpha)/(3+\alpha)$. Therefore
  $$\widetilde R(T_{Q,w})\ge
    3^{-1/3} Q^{
       5/3 +(\alpha^2+4\alpha+1)^2/(12\alpha(1+\alpha))}.$$
  Its exponent exceeds 3 iff
  $(\alpha^2+4\alpha+1)^2>16\alpha(1+\alpha)$,
  equivalent to the claimed polynomial inequality. The derivative
  $4\alpha^3+24\alpha^2+4\alpha-8$ is positive on $[3/4,1]$.
  The signs at $3/4$ and $7/9$ are negative and positive respectively,
  so this root is unique there. For $\beta>1$ one may simply restrict
  lanes to any fixed exponent between $\alpha_*$ and 1.

The rectangular exponent lower applies to the geometric sequence
of dimensions of a fixed block by the same tensor-power and padding
argument as in C916. Flooring w perturbs $\alpha$ by $o(1)$ for any
fixed positive exponent, preserving strict gaps. The factor
$3^{-1/3}$ is asymptotically immaterial but shown explicitly.

## General star design and what remains open

For any fixed t, choose independently at each copy any pair of
different Q- and w-wires (their common vertex is L). Let $r_i$
count copies whose L is at site i and $r=\max_i r_i$. Site i sees
all center keys except those $r_i$ missing coordinates. Over the
**integers**, choose an r×t Vandermonde constraint matrix with
distinct fixed column parameters. By pigeonhole choose a common
right hand side admitting $\Omega_t(Q^{t-r})$ key vectors, since
each row sum ranges over $O_t(Q)$ values. All chosen missing
coordinates are determined by the visible ones: any at most r
columns are independent over Q. Add independent center ordinates
to get $\Omega_t(Q^{2t-r})$ blocks. A sum of squares of the integer
constraint violations again splits into sitewise weights on visible
keys. Every pair of key coordinates is jointly visible at at least
one site (each coordinate is missed by exactly one site); allocate
each quadratic monomial to such a site, and allocate linear and
constant terms arbitrarily to a site that can compute them. This
fully generalizes the three-copy degeneration without requiring
a large-characteristic cap-set argument.

This framework gives reusable lower restrictions for other
regular bipartite incidence graphs whose center vertices split
into same-key classes with pairwise disjoint neighborhoods.
It is not a proof of an optimal spectral ceiling for the affine
tensor; it only optimizes these chosen star layouts. New
non-star degenerations or compressions may further tighten the
leading-one frontier.

## Reproduction

Run `PYTHONDONTWRITEBYTECODE=1 python3 fmm_C918_three_star_degenerate.py`.
The exact scouts verify the local weight expression, distinct
physical blocks for both rotations, cross-center ghost terms before
degeneration, and the surviving block wire sizes and full term
counts. See the saved log.
