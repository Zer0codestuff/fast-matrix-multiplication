# RA-11. Simultaneous recovery of partial traces from product queries

Research note, 27 December 2026. Partial result. No priority claim or external review.

## 1. Statement

Let \(n,q\ge2,\ N=n^q,\ 0<\varepsilon<1/2\). For every real PSD
matrix \(M\) of size \(N\), estimate \(\tau=\operatorname{tr}M\) within
\(\varepsilon\tau\) with probability at least \(2/3\). One call returns
the full vector \(Mx\) for a real product vector \(x\). Only calls count.
Write \(Q\) for the minimax number with adaptive queries allowed. Put

\[
 L=2q+24,\quad \alpha=3n/(n+2),\quad \beta=2n/(n+1),\qquad
 H=\max_{1\le b\le q}\min\{n^b,\sqrt{\lfloor q/b\rfloor}/\varepsilon\}.
\]

**Theorem.** In this model,

\[
 \frac{H}{262144}\le Q\le
 \min\left\{N,\left\lceil
 \frac{4000 L^{3/2}}{\varepsilon}
  \min\{\alpha^q,(q+1)\beta^q\}\right\rceil\right\}.
\]

The upper bound uses nonadaptive real queries. The lower bound below is
an alternative proof of an existing scale, with a weaker constant than
Holden's. The contribution pursued here is the upper bound. In particular

* For fixed \(q\), \(Q=\Theta_q(\min\{N,1/\varepsilon\})\) uniformly in \(n\).
  For instance the constants are absolute on the entire slice \(q=2\).
* The complex branch, simulated over the reals, beats the coefficient
  \(\sqrt N\) in the linear-in-inverse-accuracy bound exponentially in \(q\),
  since \(\beta/\sqrt n=2\sqrt n/(n+1)\le2\sqrt2/3<1\).
  This comparison concerns the unsaturated branches. Holden's fractional
  moment bound can be much smaller at fixed accuracy.
* The gap in general remains open. Even for \(n=2\) at fixed accuracy
  this does not establish a polynomial upper bound or an exponential lower bound.
  The theorem does not determine the three-parameter answer.

### Source check

The [problem page](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-11/README.md)
was checked together with the following sources.

* [Meyer, Swartworth and Woodruff, v2](https://arxiv.org/pdf/2502.08029v2),
  Theorem 7 and Section 6. The trace lower bound is for conditioned scalar
  quadratic queries. The final question concerns tight trace bounds.
* [Meyer and Avron, SIAM J. Matrix Anal. Appl. 2026](https://doi.org/10.1137/24M1720895)
  and [preprint](https://arxiv.org/abs/2309.04952). Their Kronecker Hutchinson
  variance bounds concern a particular estimator. Their Wishart RMSE lower
  bound alone would not give the requested success probability.
* [Holden, 13 September](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ra11-2026-09-13/manuscript/ra11_partial_results.tex),
  Theorem 1.1 and the interpolation and blocking arguments. This gives
  \(H/80000\), the promised product result, the small-error saturation and
  the counterexample to Conjecture 23. We reuse the simulation explicitly.
* [Holden, 14 September](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-further-2026-09-14/RA-11/manuscript.md),
  Theorems 2.1 and 2.2. The diagonal construction gives
  \(2\lceil\sqrt{6N}/\varepsilon\rceil\), with 3 replacing 6 for powers
  of two. The fixed-accuracy exponential rate \(\log n+1-H_n\), with
  \(H_n\) the harmonic number, is specific to the other branch.
  One may take the minimum with both results.
* Searches for subsequent Kronecker query and trace bounds did not locate
  a joint solution. [Recursive TensorSketch](https://arxiv.org/abs/2609.18577)
  addresses random bits for implicit matrix access. General sketch rows
  cannot be charged as single rank-one product calls here.

## 2. Local moments and why ordinary range deflation is insufficient

Throughout, star denotes adjoint, matrix norms without a subscript in
squared error expressions are Frobenius norms, and \(\|\cdot\|_{op}\)
is spectral norm. Work over either the reals or the complexes. Set
\(a=2\) in the real case and \(a=1\) in the complex case. Write
\(c=an/(n+a),\ f=n/(n+a),\ d=f+c,\ K=d^q\). Thus \(d=\alpha\) or \(\beta\).

Independently on each site draw \(x\) as follows. With probability
\(a/(n+a)\) take \(\sqrt n\) times a uniform coordinate vector.
Otherwise take independent uniform signs (real) or fourth roots of unity
(complex) in each entry. Put \(X=xx^*,\ Z=X-I\).
Then \(\mathbb E X=I\). The fourth moments match those of the corresponding
uniform sphere of radius \(\sqrt n\). Indeed, for
\(\mathbb E x_i\bar x_j x_k\bar x_l\), the phase branch contributes
one for balanced index pairs (all even multiplicities over the reals),
zero otherwise, before weighting. The axis branch contributes \(n\)
only when all indices coincide. Thus the tensor is \(n/(n+a)\) times
the sum of the two pairing indicators \(ij|kl,il|kj\) and, over the
reals, also \(ik|jl\). For the sphere these same tensors follow by
normalizing independent standard Gaussian coordinates, whose squared
radius has second moment \(n(n+a)\) and is independent of direction
by rotational invariance. In the complex case the real and imaginary
parts have variance \(1/2\). The Gaussian pairings here follow directly
from independence and the one-variable moments of orders two and four.

Consequently, for arbitrary matrices \(B\),

\[
 \mathbb E |\operatorname{tr}(Z B)|^2
  = c\|\Pi B\|^2,\qquad
 \mathbb E|v^*x|^4=d\|v\|^4.
\]

Here \(\Pi\) removes the scalar part and, in the real case, first
symmetrizes. This follows by contracting the pairings and subtracting the
squared mean. Thus the uncentered real fourth moment operator on matrices
has eigenvalues \(n,c,0\) on scalars, symmetric traceless matrices and
skew matrices, respectively. On products it tensorizes. Centering the
whole quadratic statistic removes only the all-scalar direction.
For example \(M=e_1e_1^*\otimes I^{\otimes(q-1)}\) has variance divided
by squared Frobenius norm equal to \((d-1)n^{q-1}\). A uniform
\(C^q\|M\|^2\) variance bound fails. A product rank-one projector has
second moment \(d^q\). Orthogonalizing query vectors gives access to
their span but need not capture the range of \(M\). Orthogonalizing
responses need not give access to matrix products on their span.

For a subset \(S\), write \(x_S=\bigotimes_{i\in S}x_i\). For any
matrices \(A,B\) with that input space,

\[
 \mathbb E\|A x_S\|^2\|B x_S\|^2
 \le d^{|S|}\|A\|^2\|B\|^2. \tag{1}
\]

For a single row functional on a product, condition on all but one site,
apply the local fourth moment, then expand the squared sum of squared
moduli of the remaining row contractions. Cauchy-Schwarz and induction
bound each pair by \(d^{|S|-1}\) times the product of squared row norms.
The empty product starts the induction. Another Cauchy-Schwarz on each
pair of rows of \(A,B\) and summation proves (1).

## 3. A simultaneous noisy matrix action

Use subsets of \([q]\), always permuting tensor coordinates into the
indicated order. Let \(M_S=\operatorname{Tr}_{S^c}M\), the ordinary
unnormalized partial trace, so \(M_\varnothing=\tau\). Every nonempty
marginal is PSD with trace \(\tau\), by summing diagonal compressions.
For disjoint \(S,U\), define
\[
 C_U(B)=\operatorname{Tr}_U[(I_S\otimes\bigotimes_{i\in U} Z_i)B]
\]
on matrices on \(S\cup U\), with \(C_\varnothing(B)=B\).
The local centered moment applied entrywise and iterated gives
\(\mathbb E\|C_U(B)\|^2\le c^{|U|}\|B\|^2\).
Different sets \(U\) give orthogonal terms in expectation because
a variable in their symmetric difference occurs only once and has mean zero.

Suppose old Hermitian estimates \(A_S\) for all nonempty sets are frozen.
Write \(D_S=M_S-A_S\). The crucial step for finite \(n\) is to smooth
the estimates used for centered controls. For each nonempty \(T\) set
\[
 \bar A_T=\sum_{J\subseteq T^c}
      (c/n)^{|J|} f^{q-|T|-|J|}\operatorname{Tr}_J A_{T\cup J},
 \qquad \bar D_T=M_T-\bar A_T.
\]
These weights sum to one since \(f+c/n=1\). Thus the identical smoothing
of \(D\) gives \(\bar D\). There is no assumption of consistency among
the raw estimates. Using them directly for all controls could replace
\(d=f+c\) by the larger \(1+c\) in the complement.

**Smoothing inequality.** For any \(S\), including the empty set, with
\(l=q-|S|\),
\[
 \sum_{\varnothing\ne U\subseteq S^c}
  \mathbb E\|C_U(\bar D_{S\cup U})\|^2
 \le \sum_{\varnothing\ne V\subseteq S^c}
     c^{|V|} f^{l-|V|}\|D_{S\cup V}\|^2 . \tag{2a}
\]
Here only the fresh probes are random. Apply Jensen inside each summand
and group by \(V=U\cup J\). For a fixed \(V\) put \(B=D_{S\cup V}\).
The one-site covariance identity gives
\[
 \mathbb E\|C_U(\operatorname{Tr}_{V\setminus U}B)\|^2
 \le c^{|U|} n^{|V|-|U|}\|R_U B\|^2,
\]
where \(R_U\) is the tensor product of traceless projections on \(U\),
scalar projections on \(V\setminus U\) and the identity on \(S\).
Indeed the normalized scalar matrix is \(I/\sqrt n\), so tracing that
coordinate multiplies its coefficient by \(\sqrt n\). On each remaining
contracted site the covariance is bounded by \(c\) times the traceless
projection, also over the reals where skew directions are killed.
Iterate entrywise or expand in local orthonormal matrix bases.
The Jensen weight \((c/n)^{|V|-|U|}f^{l-|V|}\) now gives the same
coefficient \(c^{|V|} f^{l-|V|}\) for each \(U\subseteq V\).
The \(R_U\) have mutually orthogonal ranges, proving (2a).

From one full product response and known quantities form, for every
nonempty \(S\),
\[
 Y_S=(I_S\otimes x_{S^c}^*) M x_{[q]}-A_S x_S
     -\sum_{\varnothing\ne U\subseteq S^c} C_U(\bar A_{S\cup U})x_S
     =F_S x_S,\qquad
 F_S=D_S+\sum_{\varnothing\ne U\subseteq S^c} C_U(\bar D_{S\cup U}).
 \tag{2}
\]
Indeed expand each complementary \(X_i=I+Z_i\). In particular \(F_S\)
is independent of \(x_S\) conditional on the old estimates. Hence
\(\mathbb E[Y_S x_S^*\mid A]=D_S\).

Fix one \(S\), abbreviate \(D=D_S\) and let \(B\) be the mean of
\(Y_S x_S^*\) over a fresh batch of \(m\) calls in the working field.
For any orthogonal projector \(P\) of rank at most \(r\) determined
before the batch,
\[
 \mathbb E[\|(B-D)P\|^2\mid A,P]
 \le \frac r m d^{|S|}\left(\|D_S\|^2+
 \sum_{\varnothing\ne V\subseteq S^c}
          c^{|V|}f^{l-|V|}\|D_{S\cup V}\|^2\right). \tag{3}
\]
Use independence of samples, drop the squared mean, and apply (1) with
\(F_S,P\), followed by orthogonality in (2) and (2a). If
\(\max_T\mathbb E\|D_T\|^2\le E\) over nonempty sets, the unconditional
right hand side is bounded by \(r h/m\), where \(h=2K E\), since
\(1+d^l-f^l\le 2d^l\).
The deterministic rank cap matters here because the projector can depend
on the old errors. No independence across subsets is needed.

Finally, with a fresh sample the scalar
\[
 W=x_{[q]}^*Mx_{[q]}-\sum_{\varnothing\ne U\subseteq[q]} C_U(\bar A_U)
 \tag{4}
\]
has conditional mean \(\tau\) and expected conditional variance at most
\((K-f^q)E\), by (2a) with empty \(S\). These scalar corrections are
real since traces of products of two Hermitian matrices are real.

## 4. Compressing a noisy action without querying the learned subspace

We use singular values in decreasing order, padded with zeros. Two
elementary facts will be useful. The best squared Frobenius error at
rank \(j\) is the sum of squared singular values past \(j\).
Indeed projection onto a candidate column space captures a sum of
squared singular values weighted by the squared projections of the left
singular vectors. Each weight is at most one and their sum is at most
\(j\), proving optimality of the leading space. For PSD matrices the
truncation is itself PSD. For a PSD matrix of trace \(\tau\), its tail
is at most \(\tau^2/(4j)\) for \(j\ge1\), since with
\(u=\lambda_{j+1}\) the tail is at most \(u(\tau-ju)\).

The best rank-\(j\) spectral error is \(\sigma_{j+1}\). Truncation
achieves this and the kernel of any rank-\(j\) approximant intersects
the first \(j+1\) right singular directions nontrivially when present.
These arguments also apply to rectangular matrices.

Run stages \(k=1,2,4,\ldots\), starting with all estimates zero. At a
stage start assume each old estimate has rank at most \(k/2\) and
\(E=96\tau^2/k\) is a valid bound in (3). This holds initially.
For each subset keep the old estimates frozen throughout the stage.
Put
\[
 p=Lk,\qquad m=\lceil4096 L^2 K k\rceil,\qquad r_j=8p\,2^j
 \quad(0\le j\le L).
\]
We have \(m\le r_L\) since \(K\le3^q\) and
\(4097 L\,3^q\le8\cdot2^L\) for \(q\ge2\). This holds at two, and
incrementing \(q\) multiplies the left side by \(3(L+2)/L<4\)
and the right side by four. Each stage uses \(L+2\) independent batches,
each shared by every subset. For one subset the procedure is as follows.

1. Form \(B\) from the first batch and take \(P_L\) projecting onto
   its column space, of rank at most \(m\).
2. For \(j=L,\ldots,1\), use a fresh \(B\) and set \(G=B P_j\).
   Choose a projector \(P_{j-1}\) of rank at most \(r_j/2\) with
   \(\|(I-P_{j-1})G\|_{op}^2\le2\sigma_{r_j/2+1}(G)^2\).
3. From the last independent batch form
   \(T=A_S+(B P_0+P_0 B^*)/2\). Replace \(A_S\) by a Hermitian
   matrix of rank at most \(k\) within twice the optimal **squared**
   Frobenius error for \(T\).

All subsets change their estimates together after step 3. Multiplication
of an empirical matrix on the right by a learned projector is offline
arithmetic. The query vectors themselves are independent of responses.

### Error of the compression

Fix the old estimates. The rank-\(p\) squared tail of \(D\) is bounded by
\(t=\tau^2/(2p)\), by retaining the old estimate and a rank
\(p-\lfloor k/2\rfloor\) approximation to \(M_S\). The same bound
holds for \(D P_j\) by right multiplication. Write
\(e_j=\mathbb E\|(I-P_j)D\|^2\), now averaging over all randomness.
Applying (3) on the first \(p\) right singular directions of \(D\)
(or all directions if fewer), and using \((I-P_L)B=0\), gives
\[
 e_L\le t+p h/m .
\]

For one compression let \(P=P_j,\ P'=P_{j-1},\ r=r_j\).
The pieces of \((I-P')D\) on right spaces \(I-P,P\) are orthogonal.
The first has squared norm at most \(\|D(I-P)\|^2=\|(I-P)D\|^2\)
by Hermitian symmetry. For the second let \(V\) project onto the first
at most \(p\) nonzero right singular directions of \(DP\), chosen inside
the range of \(P\). This is an analysis device fixed before the new
batch. The part off \(V\) costs at most \(t\). On \(V\) the squared
error is bounded by
\[
 2\|(D-B)V\|^2 + 2p\|(I-P')G\|_{op}^2 .
\]
There are at least \(r/2+1-p\) indices from \(p+1\) through
\(r/2+1\), counting padded zeros. Compare \(G\) to the rank-\(p\)
truncation of \(DP\). Thus
\[
 \sigma_{r/2+1}(G)^2
 \le\frac{2(t+\|(B-D)P\|^2)}{r/2+1-p}
 \le\frac8r(t+\|(B-D)P\|^2).
\]
Combining (3) and \(r\ge16p\) gives
\[
 e_{j-1}\le e_j+(1+32p/r)t+34p h/m
 \le e_j+3t+34p h/m.
\]
The final batch costs another \(8p h/m\) in expected squared error,
since \(B P_0-D=(B-D)P_0-D(I-P_0)\) is again an orthogonal split
and Hermitian symmetrization is contractive. Therefore
\[
 \mathbb E\|T-M_S\|^2
 \le (1+3L)t+(9+34L)p h/m
 \le \left(\frac{1+3L}{2L}+\frac{3(9+34L)}{64L}\right)
       \frac{\tau^2}k < 4\tau^2/k.
\]
If \(A'_S\) is the returned rank-\(k\) estimate, comparison with the
rank-\(k\) truncation of \(M_S\) and two applications of
\(\|u+v\|^2\le2\|u\|^2+2\|v\|^2\) give
\[
 \|A'_S-M_S\|^2\le 10\|T-M_S\|^2+2\tau^2/k.
\]
In particular \(\mathbb E\|A'_S-M_S\|^2\le42\tau^2/k \le48\tau^2/k\), as needed
for the next stage. This argument bounds the maximum of individual
expectations. It does not bound the expectation of the maximum.

## 5. Query count and exact implementation

If \(8L^{3/2}\varepsilon\ge1\), use (4) with zero estimates and
\(\lceil3K/\varepsilon^2\rceil\) samples. Its variance before averaging
is at most \(K\tau^2\). Otherwise stop after the first power of two
\(k\ge1/(8L^{3/2}\varepsilon)\). Use (4) on
\(\lceil192 K/(k\varepsilon^2)\rceil\) independent fresh samples.
In either case Chebyshev gives failure probability at most \(1/3\).
If \(\tau=0\) all oracle responses vanish and the estimates
are zero. In the staged case, summing the geometric series, the training
cost is bounded by \(2\cdot4097 (L+2)L^2 K k\le9000 L^3 K k\).
Since \(k<1/(4L^{3/2}\varepsilon)\), adding the last batch gives at
most \(\lceil(2250+1536)L^{3/2} K/\varepsilon\rceil\) working-field
calls. In the first case \(3K/\varepsilon^2\le24L^{3/2}K/\varepsilon\).
The slack to 4000 absorbs rounding even after multiplication by \(q+1\).

For complex factors \(a_i+\mathrm i b_i\), interpolate
\(M\bigotimes_i(a_i+t b_i)\) at the \(q+1\) real nodes \(0,\ldots,q\)
and evaluate at \(\mathrm i\). Each coordinate has degree at most \(q\).
This is Holden's simulation. Axis normalizations can be omitted from
queries since the only required statistics are \(Y_S x_S^*\) and
quadratics. Every omitted axis appears exactly twice in each raw
outer product and contributes a scalar \(n\). Each \(Z_i\) is rational
over the working field. Hence the computation needs only real arithmetic,
comparisons and integer loops. Comparisons involving \(L^{3/2}\) can
be squared. One may always use the exact coordinate algorithm instead.

For clarity, approximate spectral operations above also require only
finite exact arithmetic. Rank and range projection follow by elimination
and Gram inversion on independent columns. If the required tail vanishes,
use the exact range or matrix. Otherwise, bracket the eigenvalues of
\(GG^*\) or \(T^2\) by bisection from 0 to the trace, using inertia
of a scalar shift. Inertia follows by diagonalizing the Hermitian form
by congruence, pivoting on a nonzero diagonal entry. If only off-diagonal
entries remain, a sum of two coordinates with coefficient 1 or
\(\mathrm i\) on the second gives a nonzero diagonal pivot for some pair.
A zero remainder contributes only zeros. Thus one can obtain a strict
upper bound less than twice the positive target eigenvalue or tail sum.
Enumerate rational (complex rational if needed) bases and their range
projectors for the spectral task, testing the desired strict inequality
against that upper bound by inertia. For Hermitian rank approximation
enumerate \(U H U^*\) with rational entries in \(U,H\), \(H=H^*\)
of size at most \(k\), and test squared Frobenius error. Density,
continuity at full-rank bases and the strict slack guarantee termination.
No efficient implementation is asserted.

Finite rational probe laws suffice. If bounded fair bits are required,
enumerate the entire ordered probe list distribution before any responses.
For support size \(J\), round probabilities to multiples of \(2^{-b}\)
by flooring and distributing remaining units to distinct entries, with
\(2^b>12J\). Total variation is below \(1/12\). To keep the same theorem
constant, in this version use \(4K/\varepsilon^2\) rounded up in the
first case, and in the staged case use the proved stronger end error
\(48\tau^2/k\), so the original final batch has failure at most \(1/4\).
The ideal first-case failure is at most \(1/4\). Total variation
then gives the required bound even though the rounded list is dependent.

## 6. Adaptive lower bound with PSD priors and explicit TV

For each block length \(b\) put \(g=\lfloor q/b\rfloor\),
\(H_b=\min(n^b,\sqrt g/\varepsilon)\),
\(D=\min(n^b,\lfloor\sqrt g/(8\varepsilon)\rfloor)\).
Zero queries cannot work on both zero and identity. Hence assume
\(H_b\ge512\), so \(D\ge H_b/16\) and \(D\ge 32\).
Use \(s=\min(g,16D^2)\) blocks. Then
\(\varepsilon D/\sqrt s\le1/8\).

For hypothesis \(i=0,1\), in each block independently use
\[
 A=(1+i\delta)I_D+\frac{G}{16\sqrt D},\qquad
 \delta=2/(D\sqrt s),
\]
where \(G\) is real symmetric with independent upper triangular centered
normals of variance two on the diagonal and one elsewhere. Embed the
block by zeros in size \(n^b\), take the tensor product of the blocks
and tensor with a fixed trace-one coordinate projector on unused sites.
Initially analyze unconditioned normals, extending the algorithm by
arbitrary default actions on invalid histories and stopping at its
round budget. This is purely a comparison of transcript laws. A stronger oracle gives one
arbitrary full matrix-vector action in each block per round. It simulates
the requested oracle by restricting each block's product input and
tensoring the responses with the known residual action.

### Transcript calculation

The Gaussian density is proportional to \(\exp(-\operatorname{tr}G^2/4)\)
in symmetric coordinates, invariant under orthogonal conjugation
(the Frobenius volume differs by a constant from coordinate volume).
For each block remove the span of previous queries from the new input.
The removed action and the projections of the new response onto the old
span are already known by symmetry. A nonzero residual can be normalized
for analysis. In an orthonormal basis beginning with that direction
inside the unqueried space, the remaining Gaussian principal block has
the same independent entry law with the original scale. Indeed revealing
the first column leaves the complementary principal block independent,
and the next basis change, conditional on the observed transcript and
algorithm coins, is fixed. This proves the claim inductively and preserves
conditional independence of the hidden blocks. Redundant queries cost no
information. The argument works even with interleaved choices across blocks.

Only one fresh diagonal normal changes mean by \(\delta\), at variance
\(2/(256D)\). For equal variance \(v\), direct expansion of the log
density ratio gives KL divergence \(\delta^2/(2v)\). Multiplying
conditional densities and taking expected logs thus bounds transcript
KL after \(t\) rounds by \(64Dst\delta^2=256t/D\), including common
random coins. Therefore for \(t\le D/16384\) the transcript TV is at most
\(\sqrt{1/128}<1/10\). For completeness, on any event the divergence
is at least that of its Bernoulli probabilities, by Jensen applied to
the likelihood ratio times its logarithm on the event and its complement.
Bernoulli divergence as a function of its first probability has zero
value and derivative at equality and second derivative at least four.
This gives twice the squared probability difference, hence the TV bound.

### Conditioning on good inputs

For a fixed unit vector \(u\), \(u^T G u\) is normal of variance two
by invariance. A maximal Euclidean \(1/4\)-separated set on the unit
sphere covers it and has at most \(9^D\) elements by disjoint balls
of radius \(1/8\) in the radius \(9/8\) ball. Approximating an extremal
eigenvector by a net point changes its quadratic by at most
\(\|G\|_{op}/2\). Thus the probability any block has
\(\|G\|_{op}>16\sqrt D\) is at most
\(2s9^D e^{-16D}<1/1000\). Here the Gaussian tail follows from Markov
applied to the exponential with moment generating function \(e^{t^2}\)
by completing the square. For the numerical bound use \(9<e^3\),
\(s\le16D^2\) and \(e>2\), giving a decreasing bound
\(32D^2 2^{-13D}\) from \(D=16\). Outside this failure event all
blocks are PSD.

Let \(\eta_j=\operatorname{tr}(G_j)/(16\sqrt D)\). They are independent
with variance \(1/128\). By Chebyshev and Markov respectively,
\[
 |\textstyle\sum_j\eta_j|\le\sqrt s/2,\qquad
 \textstyle\sum_j\eta_j^2\le s/8
\]
fail with probabilities at most \(1/32\) and \(1/16\), respectively. To justify a logarithmic
expansion also require \(\max_j|\eta_j|\le D/2\), failing with probability
at most \(2s e^{-16D^2}<1/1000\) by the same Gaussian calculation.
Condition each prior on all four good events. This costs less than
\(0.096\) in TV per prior, also after observation, since a law is a
mixture of its conditional laws. The conditioned transcript TV is
strictly below \(0.292<1/3\).

For \(|x|\le1/2\), integrating the derivative of
\(\log(1+x)-x\) gives absolute value at most \(x^2\).
Each block trace is \(D(1+i\delta)+\eta_j\).
Since \(\log(1+x)\le x\), the upper deviation
for hypothesis zero is at most \(\sqrt s/(2D)\). For hypothesis one
the lower deviation is at most \(\sqrt s/(2D)+s/(8D^2)\).
The separation in log trace is thus at least
\[
 \left(\frac{2}{1+2/D}-1-\frac{\sqrt s}{8D}\right)\frac{\sqrt s}{D}.
\]
The coefficient is at least \(32/17-3/2>3/8\).
Here \(\log(1+\delta)\ge\delta/(1+\delta)\) was used. The required
relative-error intervals are disjoint across the two conditioned supports
because \(\log((1+\varepsilon)/(1-\varepsilon))\le3\varepsilon\)
by integrating \(2/(1-x^2)\) on this range. A successful estimator
would thus give an event with probability difference at least \(1/3\),
a contradiction. This proves \(Q>D/16384\ge H_b/262144\) in the
nontrivial case. Maximize over \(b\).

## 7. Scope of the obstruction

A diagonal matrix is recovered with one all-ones query. A fixed known
block decomposition allows simultaneous actions as above. Against
identity, an additive positive rank-one spike is exposed by any query
with nonzero overlap. With \(y=(M-I)x\), its trace increment is
\(\|y\|^2/(x^*y)\). Random continuous product inputs have nonzero
overlap almost surely for any fixed nonzero spike, since the overlap is
a nonzero multilinear polynomial (condition on one variable at a time).
Small overlap does not by itself imply small TV in this oracle.
Even with Gaussian noise, information is computed on orthogonalized
innovations, which need not be product vectors. Bounding individual
overlaps without controlling the span would leave a gap. The lower bound
above uses no such assertion and leaves the optimal tensor-order dependence
unresolved.

## 8. Verification scope

Run `python3 -IB verify.py`. Optimized execution is rejected explicitly.
The deterministic replay enumerates the real and complex probe laws up to
global phase for the two-site and three-site examples at local dimension
two. It compares raw oracle outer products to the centered expansion,
checks the smoothing weights and inequality, and verifies interpolation.
It separately tests all local fourth-moment entries through dimension
five, rational compression examples in a product sign basis, orthogonal
Gaussian innovation covariances, trace separation, TV budgets and query
counts. The finite examples use integer or rational arithmetic including
small exactly representable Gaussian integers. Auxiliary numerical tail
and logarithm checks use floating point. The compression examples use
small rank budgets to exercise individual steps, not the enormous
worst-case training schedule. The replay is a check on the derivation,
not a formal proof or a search over all possible adaptive algorithms.
