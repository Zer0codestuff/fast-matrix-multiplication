# Connected masked-work separation at every polynomial density

**Internal candidate.** Fix a large binary label degree m, and an
integer s→∞ with \(s\le m^2/2\). There is a connected \(Q=2^m\)-
regular bipartite mask on \(N=2^{m+s}\) vertices per side, with
\(E=2^{2m+s}\) specified edges. Let \(u=\min(s,m)\). For
\(1\le w\le 2^{2\cdot10^{-9}u}\), its ordered multiplication has
an exact all-associative-unital-ring circuit with
\[
 O(E)\ \text{total scalar arithmetic},\qquad
 E+O(E2^{-10^{-9}u})\ \text{paired data products}.
\]
In the coordinate-preserving physical dense-call comparator the
separately charged rank is \(\Omega(E\max\{1,wu/m\})\), hence
\(\Theta(Ew)\) whenever \(s/m\) is bounded away from zero.
For each fixed density exponent \(1<\sigma<2\), taking
\(s=\lfloor(2-\sigma)m/(\sigma-1)\rfloor\) gives \(E=\Theta(N^\sigma)\)
and polynomially growing width with a sharp restricted separation.
At \(s=\lfloor m^2/2\rfloor\), the graph is still connected and
regular, with \(E=N\,2^{\Theta(\sqrt{\log N})}\), and it has a
superpolylogarithmic allowed width. No padding with isolated
vertices is used. This is not a square MM improvement, arbitrary
mask theorem, intrinsic rank lower, or setup bound.

RR-SUNIT-INTERCEPT-PERIODIC-RANDOM-COVER-SHARP-SEPARATION.md
and RR-SUNIT-INTERCEPT-PERIODIC-DENSITY-SPECTRUM.md treat
projections of the physical affine intercept, restricting the
number of live intercept bits to at most m. Here the extra bits
are **new bilinear voltages**, selected to vanish identically on
the actual local slope-by-abscissa space. They create arbitrary
numbers of identical tiles without changing their algebra or
destroying connectedness.

## 1. Independent artificial intercept voltages

Use the binary two-projection S-unit spaces A,X,C in
\(K=\mathbb F_{2^m}\) with \(AX\subset C\). With \(F=3\cdot10^7\),
pick their genus at scale \(u/F\le g\le 2.1u/F\), as in the
periodic proof. Write \(q=d_A+d_X+d_C\le2371g\). Evaluation at
a degree-m place remains legitimate since the total divisors are
much smaller than m. Pick a binary linear projection \(P_C:K\to C\)
that is identity on C. Set \(\ell=\lfloor g/4\rfloor\),
\(D=2^\ell\), \(b=s-d_C-\ell\ge0\), and \(B=\mathbb F_2^b\).

Construct a bilinear map \(H:K\times K\to B\) such that:
1. \(H(A,X)=0\) identically;
2. together the coordinates of \(P_C(ax)\) and H(a,x) are
   independent binary bilinear forms;
3. for any fixed \(z\notin\{0,1\}\),
   \(H(1,1)+H(z^{-1},z)=0\).

Indeed the binary space of bilinear functionals on \(K\times K\)
has dimension \(m^2\). The first and third conditions cost at
most \(d_A d_X+1\) independent linear conditions, as witnessed
by evaluations on basis pairs and one combined value. The
\(d_C\) coordinate forms of \(P_C(ax)\) are independent since
\(a=1\) makes that map onto C. Inside the common annihilator
choose \(b\) forms independent modulo their span. This is possible
when \(b\le m^2-d_A d_X-1-d_C\), which holds for all large m
uniformly in \(s\le m^2/2\), since \(q\ll u\le m\). All this can
be done by ordinary binary linear elimination. The composite
bilinear voltage \(F_0(a,x)=(P_C(ax),H(a,x))\) consequently has
its values spanning all of \(C\oplus B\).

Define the untagged bipartite graph by
\[
 (a,\beta,\gamma)\ \longleftrightarrow\
 (x,\upsilon,\eta)
 \quad\Longleftrightarrow\quad
 (\upsilon,\eta)=(\beta,\gamma)+F_0(a,x).
\]
Here \(a,x\in K\) and \((\beta,\gamma),(\upsilon,\eta)\in C\oplus B\).
Dropping \(\gamma,\eta\) gives the same simple quotient incidence
graph \(\upsilon=\beta+P_C(ax)\) used by the periodic construction.
For every quotient base edge choose an independent uniform
permutation of [D] and impose it on the tags of every physical
edge above that quotient edge. This makes the full tagged graph
a B-cover of the random quotient D-cover, with its remaining
coordinates paired by \(\eta=\gamma+H(a,x)\). Each tagged row has
one neighbor for each x, hence degree Q and the stated N,E.

## 2. Connectedness and rectangle price

The untagged graph is a voltage cover of the complete bipartite
graph on the slopes/abscissae. At any fixed left slope a, the
4-walk through slopes a,a' and abscissae x,x' has additive
voltage \(F_0(a+a',x+x')\). As a',x,x' vary, these voltages
span all of \(C\oplus B\). Thus every intercept at that slope is
reachable and the untagged graph is connected.

To force connectedness after adding the random D tags, choose
the left slopes \(a_0=0,a_1=1,a_2=1+z^{-1}\) and abscissae
\(x_0=0,x_1=1,x_2=z\). Take the alternating closed walk
\(a_0,x_1,a_1,x_2,a_2,x_0,a_0\). Its voltage is
\(F_0(1,1)+F_0(z^{-1},z)=0\): the C components agree,
and the B components agree by condition 3. Starting at any
initial intercept this is an actual 6-cycle with all slope-
abscissa pairs, and therefore all quotient permutation keys,
distinct. Its holonomy is a uniform random permutation, a
single D-cycle with probability \(1/D\). This forces the
physical D-cover to be connected by base paths from that fiber.

Independently, as in the periodic cover proof, the simple
quotient graph's independent tag permutations yield the
simultaneous rectangle envelope
\[
 e_q(A_0,B_0)\le
 \frac{A_0 B_0/w+8(A_0+B_0)\log N_q}{\log(1+D/w)},
 \qquad N_q=2DQ|C|.
\]
Its failure probability is less than \(4N_q^{-14}<1/D\),
so there is a connected realization obeying the envelope.
The exact B-cover transfers this bound unchanged by summing
the integer level sets of selected fiber multiplicities. With
\(\log N_q=O(m)\), \(\log(1+D/w)=\Omega(u)\), the call-flattening
argument from the periodic cover theorem gives
\(\Omega(Ew u/m)\); output flattening contributes \(\Omega(E)\).
Both bounds apply even if the dense calls compute off-mask
entries and mix the output cells, but not if their input
preparation mixes distinct physical vertices. The separate
bounded-mixing theorem can also be transferred with these log
ratios. Constant-density edge deletions preserve the work/price
estimates, not automatically connectedness.

## 3. Strict tile work even when s≫m

Fix coset representatives a0,x0 of A,X. At a local slope
\(\alpha\in A\), abscissa \(\xi\in X\), embed the two intercepts
as \((\beta,\gamma)+F_0(\alpha,x_0)\) and
\((\upsilon,\gamma)+F_0(a_0,x_0)+F_0(a_0,\xi)\).
The residual equation is exactly \(\upsilon=\beta+\alpha\xi\)
because \(F_0(\alpha,\xi)=(\alpha\xi,0)\). As before a specified
edge has unique intercept tile holder \(\gamma\in B\), and the
permutation template depends on \(a_0,x_0\) and local base
edge, not on \(\gamma\). The lifted signed tape and full D²
literal bank are the same in every tile.

Use batches of \(2^{b_0}\) tiles with \(b_0=u-d_C-\ell\le b\),
partitioning the \(2^b\) holders exactly into such batches.
Their bank decode outside exponent is \(q+\ell+b_0
=d_A+d_X+u\ge u\), within a fixed ratio of u. The bound
\((q+\ell)^2/u<.394g+O(1)\) and the bank deficit .626g from
the periodic proof apply unchanged (now \(\log_2 w\le.06g\)).
The shared matching decoder's row log d gives a still smaller
cutoff loss. Splitting batches is essential if \(s/u\to\infty\):
it keeps the rectangular thin Work theorem's compact aspect
constants uniform instead of assuming they persist at a
vanishing aspect. Fixed coefficients and all w=1 edge cases
are just as before. Every batch costs O of its physical outputs,
and summing yields strict O(E) without a hidden dependence on
the large artificial intercept dimension. The same product
ledger gives the paired surplus stated at the start.

This theorem uses already-known thin dense linear routines
and the already-audited local S-unit tape. The added step is an
independent high-dimensional family of vanishing voltages,
with exact connectedness and the same sharp comparator over
all fixed density exponents. No absolute novelty beyond these
matched constructions, or standalone all-degree graph
incidence theorem, is inferred.
