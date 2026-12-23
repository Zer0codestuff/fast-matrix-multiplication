# Exact communication exponents for ordinary matrix multiplication

23 December 2026. **For every fixed rectangular aspect ratio and
fast-memory scaling, we determine the sequential word-I/O exponent
of formal exact matrix multiplication over every field.** The lower
bound applies to every scalar straight-line schedule, including
nonlinear intermediates, division and arbitrary recomputation. It
does not assume any particular arithmetic graph or a bilinear
algorithm. A separate distributed bound does not assume balanced
arithmetic work. Neither result changes the arithmetic exponent.

Let the physical row, shared and column sizes be
\(N_1=\lceil n^a\rceil,N_2=\lceil n^b\rceil,N_3=\lceil n^c\rceil\).
Let \(M=\Theta(n^\mu)\) be the number of fast words with enough
constant workspace for arithmetic, \(a,b,c,\mu\ge0\), and put
\(\Lambda=\max(a+b,b+c,c+a)\). Write \(\omega(v)\) for the all-field
rectangular arithmetic exponent of shape \(v=(v_1,v_2,v_3)\).
The optimal sequential communication exponent is
\[
\mathcal Q(a,b,c;\mu)=
\begin{cases}
\mu+\omega(a-\mu/2,b-\mu/2,c-\mu/2),&\mu\le2\min(a,b,c),\\
\Lambda,&\mu\ge2\min(a,b,c).
\end{cases}
\tag{1}
\]
The formulas agree on the boundary. The meaning of optimal
exponent is a lower bound \(\Omega(n^{\mathcal Q})\), and an upper
bound \(O_\varepsilon(n^{\mathcal Q+\varepsilon})\) for each fixed
\(\varepsilon>0\). For the second branch the upper is
\(O(n^\Lambda)\). The model counts one base-field element per word,
all inputs start in slow memory and all distinct output coordinates
end there. It excludes bit packing, comparisons, data-dependent
addresses and identities valid only pointwise on a finite field.

For square products the finite bound simplifies to
\(Q=\Omega(n^2+n^{9/4}/M^{1/8})\). Thus the usual recursion's
communication exponent is optimal even among algorithms that use
unlimited arithmetic work and discard or recompute arbitrary
intermediates. As an asymmetric example, for shape \((1,3/4,1)\),
communication is input/output-linear already at \(\mu=1\),
although the whole matrices use \(\Theta(n^2)\) words. For shape
\((4,3,2)\) at \(\mu=1\) the exponent is \(5881/840\)
\(\approx7.001190476\), versus \(197/28\approx7.035714286\) from
recursing with the original aspect ratio until the first
matrix-size constraint becomes active.

## 1. Mixed jets turn a schedule into a cover by small tensors

Use the algebraic closure of the coefficient field to pick one
basepoint \((A_0,B_0)\) avoiding all denominator zero loci of the
finite program. Substitute \(A=A_0+xX,B=B_0+yY\) with
\(x^2=y^2=0\). The coefficient of \(xy\) at the output is \(XY\).
Every basepoint inversion is inversion of a unit of this ring.
This works in every characteristic without factorial division.

Partition operations into blocks, and treat incoming words of
each block as independent ports at their actual basepoint values.
Write \(m_{\rm in},m_{\rm out}\) for the mixed coefficients and
\(\ell_X,\ell_Y\) for the first-order input coefficients. Expansion
of the regular rational functions of each block gives
\[
 m_{\rm out}=L m_{\rm in}+\beta(\ell_X,\ell_Y),\qquad
 \beta:K^{u}\times K^{u}\longrightarrow K^v ,
\tag{2}
\]
where \(u,v\) count incoming and outgoing words. Indeed the
linear part alone sees \(xy m_{\rm in}\); the quadratic part alone
combines \(x\ell_X\) and \(y\ell_Y\). The first-order coefficients
of the external inputs start in disjoint banks and propagate
linearly. All initial mixed coefficients are zero.

Thus the mixed coefficients satisfy a linear system driven by
the fresh \(\beta\) values. In chronological event order it is
triangular: each outgoing port depends only on incoming ports
available before that event. This continues to hold if a block
is a processor with an interleaved tape and the block interaction
graph has cycles. Superposition gives
\[
            XY=\sum_\nu W_\nu\beta_\nu(U_\nu X,V_\nu Y).
\tag{3}
\]
This is a linear restriction from a direct sum of tensors of
sizes \(u_\nu\times u_\nu\times v_\nu\). Recomputed values are
just additional events, with no bound on how many may occur.

## 2. Spectral traffic bound and proof of (1)

Use **the already-published contact tripod** of Virginia
Vassilevska Williams,
[*The exponents for rectangular matrix multiplication are also
tight*, Lemma 3](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf#page=3),
which credits OpenAI's November 24 proof for the underlying
motion, synchronization, sphere and compression machinery. This
is a single tripod with an actual origin in the space, over the
algebraic closure of each finite field. For positive arm lengths
\(r_i\) its common label has price per bit
\[
       D(r)=r_1+r_2+r_3-\left(\sum_i1/r_i\right)^{-1}.
\]
Dividing the price by \(D(r)\) gives the logarithm of a spectral
point. Transporting an arbitrary tensor of format \(d_1,d_2,d_3\)
from the origin to the tips bounds that point by
\(\prod_i d_i^{r_i/D(r)}\). A matrix multiplication tensor has one
wire for each physical axis, opposite one arm. If \(S_i\) are
its three mode dimensions, its value is
\(\prod_i S_i^{r_i/D(r)}\). Spectral points are additive on direct
sums and monotone under restriction.

The resulting numerical inequalities for any cover (3) hold over
all fields. All its finitely many coefficients and maps generate
a finite-type \(\mathbb Z\)-subalgebra of the coefficient field.
Every maximal ideal of this subalgebra has a finite residue field;
reduce the polynomial restriction identity there. All declared
dimensions are preserved, even if some tensor supports shrink.
No rational program is reduced, and no contact tripod in
characteristic zero is assumed. By continuity arm lengths
approaching zero or infinity may be used in a supremum.

Now cut the sequential execution after every \(M\) transfers.
There are at most \(k=Q/M+1\) blocks, with \(u_\nu,v_\nu\le2M\)
from the resident words and the slow-memory operations. Therefore
for every positive \(r\),
\[
 k\ \ge\
 \exp\left(\frac{\sum_i r_i\log(S_i/(2M))}{D(r)}\right).
\tag{4}
\]
If \(N_i\ge\sqrt{2M}\) for all axes, the supremum of the exponent
on the right is exactly
\(\omega(\log(N_1/\sqrt{2M}),\log(N_2/\sqrt{2M}),
\log(N_3/\sqrt{2M}))\). This is the weighted-price optimization
in Theorem 1 and §4 of the rectangular paper, applied to the
*residual* shape. More generally, if \(\mu\le2\min(a,b,c)\),
\(\log(S_i/(2M))=(s_i-\mu)\log n+O(1)\), with \(s_i\) the
mode exponents. The error is uniformly \(O(1)\) after normalization,
since \(\sum_i r_i/D(r)\le9/8\) by arithmetic–harmonic mean.
This also covers equality at the boundary. Each external input
word and output word must be transferred: every input variable
occurs in some formal product entry, and each output is a distinct
noninput formal expression. Consequently \(Q\ge n^\Lambda\) up
to a constant, and \(Q+M=O(Q)\) in this first regime. This proves
its lower; input/output size alone proves the second lower.

**Upper below the boundary.** Tile all three physical axes
by the same side \(h=\Theta(\sqrt M)\), with a small enough
constant to keep inputs, outputs and scratch tiles in fast
memory. The outer problem then has exponent shape
\((a-\mu/2,b-\mu/2,c-\mu/2)\). Use its optimal *bilinear*
algorithm with \(n^{\omega+\varepsilon}\) scalar operations,
implemented by a fixed recursive bilinear scheme or padding to
one, as in §4.1 of the rectangular paper. At each outer base
node the only products are a left input linear combination
times a right input linear combination. The ordered coefficient
identities therefore hold over the noncommutative algebra
of square tiles, with no commutation of products.
Simulate every outer operation at an \(O(M)\) word-transfer
cost, placing temporary tiles in slow memory. For a block
product the entire computation occurs in fast memory.
Total traffic is \(O_\varepsilon(n^{\mu+\omega+\varepsilon})\).
In particular, this is **not** aspect-ratio-preserving recursion
all the way to the cache: only the outer recursion has the
residual shape.

**Upper at or above the boundary.** If \(\mu\ge\Lambda\),
all three matrices fit up to a constant number of panels,
with linear input/output cost. Otherwise relabel the physical
axis exponents \(d_1\le d_2\le d_3\), regardless of whether the
shortest one is a row, column or shared index. Choose tile
exponents \(t_1=d_1\) and \(t_2+t_3=\mu\), with
\(d_1\le t_i\le\min(d_i,\mu-d_1)\) for \(i=2,3\).
The interval
\([\max(d_1,\mu-d_3),\min(\mu-d_1,d_2)]\)
for \(t_2\) is nonempty because \(2d_1\le\mu<d_2+d_3\)
and \(d_1\le d_2,d_3\). All pair areas are \(O(M)\).
Constant-factor rounding shrinks each tile enough to fit and
leaves \(O(1)\) blocks along the shortest axis. The elementary
outer algorithm has \(O(n^{d_2+d_3-\mu})\) ordered block updates,
each moving \(O(M)\) words, including when a partial sum must be
read and written. This gives \(O(n^\Lambda)\).

## 3. Distributed bound

For each processor \(i\), let \(I_i^X,I_i^Y\) count initially
held coordinates of the two inputs and \(O_i\) its required
final coordinates. Let \(R_i,S'_i\) count receives and sends.
Take its whole interleaved tape as one block in (2). For the two
first-order variations, initial words of the opposite input are
zero, so its effective tensor core has dimensions at most
\[
            d_{i1}=I_i^X+R_i,\quad d_{i2}=I_i^Y+R_i,\quad
            d_{i3}=O_i+S'_i .
\]
Equations (2)–(3) still apply with this reduced first-order
format; the linear mixed propagation is unchanged. For all
positive price arms \(r\),
\[
               \sum_i\prod_j d_{ij}^{r_j/D(r)}
                         \ \ge\ \prod_j S_j^{r_j/D(r)}.
\tag{5}
\]
For square shape, take equal arms. If all ownership counts
are at most \(B=O(\lceil n^2/P\rceil)\), then maximum per-processor
traffic is at least \(n^2/P^{8/9}-B\), with no load balancing
or local-capacity assumption. Originally replicated words
count in the initial ownership of each processor already
holding them. The rectangular distributed inequality is a
lower bound, not an optimality claim in all distributed regimes.

## Prior work and verification

[Ballard–Demmel–Holtz–Schwartz](https://arxiv.org/abs/1109.1693)
give I/O bounds for fixed classes of recursive matrix
multiplication graphs. [Ju–Zhang–Solomonik](https://arxiv.org/abs/2107.09834)
treat rank expansion of nested bilinear algorithms.
[Rectangular Matrix Multiplication in the Low-Bandwidth Model](https://arxiv.org/abs/2606.04652)
concerns a distributed point-to-point bit-message model, not
this sequential scalar-memory problem. The December 2026
[universal asymptotic-rank theorem](https://hexagonmath.org/2612.05793v1)
alone would give only \(2/\sqrt3-1\) in the denominator of the
square memory law, not \(1/8\). Our use of the particular
tripod is decisive. The rectangular arithmetic formula and
contact tripod are prior results, not novelty claims. The
new steps are the arbitrary-tape tensor cover, the spectral
I/O lower bound and matching residual-shape blocking.

The included exact replay checks coefficient-by-coefficient
jet extraction with division, nonlinear expressions, recomputation,
and cyclic groups of interleaved operations. It also checks
exact rational instances of the phase arithmetic and tile
constraints. These are finite checks; the asymptotic and
spectral arguments are proved above, not inferred from fixtures.
