# C919 · The transitive three-star layout is best at the threshold in this family

This optimizes the **certificates from C918's fixed-layout full-star
family**, not all possible restrictions/degenerations of the affine
masked tensor. It explains why just taking more full stars in fixed
rotations will not improve the $.7673269\ldots$ leading-one ceiling
proved there. Allowing non-full stars, different subgraphs at each
block, or other linear/monomial operations is outside this conclusion.

Use t copies. Each chooses an ordered pair of distinct tensor-site
edges for its Q-wire and w-wire respectively. The shared site is the
original variable line L, opposite the one missing edge. Let
$\mu=(\mu_1,\mu_2,\mu_3)$ be the frequencies of the missing edges, so
$\mu_i\ge0$, $\sum\mu_i=1$. The C918 parity degeneration (or its
integer Vandermonde generalization) guarantees
$\Omega_t(Q^{2t-t\max_i\mu_i})$ disjoint full-star blocks. For the
fixed layout, packing disjoint blocks of the full size cannot improve
that scalar exponent: at site i, the entire tensor product site
dimension has exponent $2t+e_i$ in Q (times its data-lane size),
where $e_i$ is the number of copies in which it sees the original
output edge. The full fixed-center block has exponent $e_i+r_i$ in Q
(times exactly the same data-lane size), where $r_i$ counts its
variable line roles. Thus the number of disjoint equal blocks is
at most $Q^{2t-r_i}$ for each i. Here $r_i/t$ is the frequency of
the missing edge opposite site i; take the largest.

Put $\alpha=\log_Q w$, and let $x\in\mathbb R_{\ge0}^3$ record the
normalized exponents of the three tensor-edge wires for the block.
Its coordinates are the role frequencies of a Q-wire plus $\alpha$
times those of a w-wire. The resulting certified exponent is
$$
     2-\max_i\mu_i + \omega_F(x).
$$
By the asymptotic spectrum description, $\omega_F(x)$ is convex in
$x$ (a point still evaluates three pairwise wire sizes by their
logarithmic weights, so it is a supremum of linear forms).
For a fixed missing-edge distribution $\mu$, this convexity permits
maximizing over a single orientation for each of the three missing
edge classes: splitting a class between orientations only forms
a convex combination of exponent vectors. After fixing these
discrete choices, on each region with one specific $\mu_i$ maximal,
the whole objective is convex in $\mu$. Its maximum is at a vertex
of that polytope. Up to permutation these vertices are
$$
    (1,0,0),\qquad (1/2,1/2,0),\qquad (1/3,1/3,1/3).
$$
This follows by intersecting the two-dimensional frequency simplex
with its two inequalities selecting the maximal coordinate. Thus
only the one-, two-, and three-copy layouts need be considered for
this fixed-layout family (rational frequency approximation, if
needed, is immaterial).

For completeness at $\alpha=77/100$ the all-field rectangular formula
of [Vassilevska Williams](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf)
evaluates these possibilities as follows:
- one missing edge: exponent $277/100 <3$;
- two equally frequent missing edges: three values
  $10977/3850$, $3158742841/1090320000$, $467529/160000$,
  all below 3;
- three equally frequent: cyclic $3593/1200<3$ and transitive
  $4909399441/1635480000>3$.

All these individual formulas are nondecreasing in $\alpha$ by
lane padding. Therefore every layout other than the balanced
transitive choice fails to certify a polynomial gap by or before
$\alpha=77/100$. The balanced transitive layout first crosses 3 at
C918's root $\alpha_*<77/100$. This confirms that more copies
of this same full-star recipe do not by themselves lower the
threshold. It does not show that rank is $Q^3(1+o(1))$ below that
root, and does not say that larger tensor-power degenerations in
general are exhausted.
