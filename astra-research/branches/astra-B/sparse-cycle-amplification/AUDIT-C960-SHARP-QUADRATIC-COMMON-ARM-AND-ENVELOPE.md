# Independent C960 audit: common-arm pencil, final envelope, and matched prior

**PASS in the requested scope.** Read C960 §§1–2 and §6 against
the C959 common-arm lemma and the established shifted-block interface.
This audit does not claim a new fixed-center bilinear theorem, a border
lower bound, functional agreement over \(\mathbb F_2\), or priority
against every unpublished argument.

## Common arm and right-chain reductions

For a formal tape W applied to products of homogeneous gate arms after
taking degree two, output independence gives rk W=E. On each plane
\(L_p=(u_i p)_i\), all target brackets vanish; the restrictions of the
q gate polynomials lie in a space of dimension at most s=q−E. They
give at most s equations in 2N coordinates; the homogeneous common
zero set contains the origin and has a component of dimension at least
2N−s. Since each equation in the original product inventory factors,
the set is exactly a finite union of linear spaces, one per selected
arm assignment. The low-rank locus for an assignment on \(L_p\) is
closed by homogeneous minors in projective p. A finite union of proper
closed subsets cannot cover \(\mathbb P^1_{\bar k}\). Hence one
global assignment works on every p, including small characteristic;
extension of scalars preserves the exact formal identity.

On \(Z\), active adjacent sites are either proportional rank-two maps
or have a common rank-one image: if one map has rank two, add its
kernel vector to two independent images, forcing the other map to
kill that kernel; afterward \(v\wedge Lv=0\) forces L scalar.
For generic p all rank-one sites disappear from \(Z\cap L_p\), and
each rank-two component contributes at most one dimension. From a
choice of one representative per rank-two component, all integer
left counts in the interval between pure-left and pure-left+mixed
occur. If balance is allowed their product is at least
\((m_{\rm comp}^2-1)/4\); otherwise maximize the minority.
The no-edge mixing estimate bounds the total entire opposite active
side by \(O(\theta^2N/\delta)\), since the numerous pure vertices
are isolated in the **induced active graph** and therefore have no
edges to any active opposite site. This gives
\(k= \dim U_p \ge 2N-s-O(\theta^2N/\delta)\).
Take \(D\ge1\) (the stated large-degree result and \(\theta\) already
presuppose this).

Ordinary Kronecker right blocks give \(\nu+1\) independent coefficient
vectors per chain, one vector in the generic kernel and
\(\sum(\nu+1)\le N\). Discarding \(\nu>M\) costs at most N/(M+2).
The two-lane coefficients \(u_b\otimes e_0+u_{b-1}\otimes e_1\)
remain independent: first project to lane 0 for coefficients
0 through \(\nu\), then to lane 1 for the last coefficient.
Since the selected arm functionals vanish identically on each moving
point, they vanish on its polynomial coefficients (infinite
algebraic closure). All moving points span the coefficient space, so
any nonzero first factor is nonzero for **generic** moving parameter
and suitable physical coefficients; it need not be nonzero at every
p. On restriction to this left coefficient space every selected
arm is pure right. Drop the other arm's right part: its total pure
right contribution already sums to zero. Independently quotient out
original output factors outside the physical output image (choose a
complement whose projection of the chosen terms is independent).
This deletes at least E−e_res slots and leaves rank at most e_res+s.

## Final envelope

From the shifted-block surplus and right-output lift, 
\(\sum_{\ell}\sqrt{e_\ell}=O(N/\sqrt{\delta})\).
For \(e_\ell\le\delta D\), charge \(e_\ell\le
\sqrt{\delta D}\sqrt{e_\ell}\), so loss h is \(O(N\sqrt D)\).
For larger blocks charge at least \(\sqrt{\delta D}\),
so there are \(O(N/(\delta\sqrt D))\) whole blocks kept, with that
same upper bound on the Kneser stabilizer dimension. The right
compression cost s* is \(O(N/(\delta\sqrt D))\), since the
number of generic points is \(M+3=O(1/\delta)\).

For left kernel on retained slots, choose independent physical row
pivots and right pivots in the common V*. Projection to these pivots
gives independent edge monomials; the omitted physical columns
cost at most D times their count. Right kernel Y is tested with a
different lane p' so the contraction pairs nontrivially with q(p).
The same generic pivot row set I works. All these pair products are
in the lost h-space, hence mixing gives
\[
  \frac{\delta D}{2}\dim Y-\lambda\sqrt{N\dim Y}\le h.
\]
Young yields \(\dim Y=O(h/(\delta D)+\theta^2N/\delta^2)\).
These are separate code estimates, not an independence assumption
between the codes. Compare their Kneser product dimension with
\(m+r_j\); then \(r_j\ge k'-O(N/(\delta\sqrt D)+
N\theta^2/\delta^2)\). The skew loss \(j r_j/d+r_d/d\)
has that bound using \(j=\lfloor\sqrt D\rfloor\), \(d=\Theta(\delta D)\)
and \(r_i=O(N)\) (wrong-lane images live in the output kernel).
The ordinary output lift moves from e0 back to e_res, so no
unknown full e_res or lost-edge count remains in the excess.
When \(\delta>C(D^{-1/4}+\theta^{2/3})\),
the two errors divided by \(\delta N\) are
\(O(C^{-2}+C^{-3})\), proving the advertised contradiction.
On the affine graph the centered singular norm is \(\sqrt Q\):
row Gram matrices have diagonal Q, between-slope entries 1 and
same-slope off-diagonal entries 0, giving \(Q I+J-\bigoplus J_Q\).
Thus the error terms are \(Q^{7/4}\) and \(Q^{5/3}\), the former
dominant.

## Explicit prior reduction attempt in the same model

[Winograd 1968](https://doi.org/10.1109/TC.1968.227420) is the
original quadratic upper; one shared diagonal product per incident
vertex plus one mixed-arm product per requested edge gives E+2N.
[Waksman's refinement](https://doi.org/10.1109/T-C.1970.222926)
uses division by two in the dense case to trim a constant; the graph
forest version likewise concerns an upper, not a sharp lower.
[Bläser's small-format result](https://www.sciencedirect.com/science/article/pii/S0885064X02000079)
is ordinary bilinear rank, so restriction or comparison to it cannot
lower-bound the more general quadratic tape. C958's near-matching
mixed-split bound is likewise for the restricted original/swapped
arms, not every quadratic gate.

The nearest matching **formal quadratic code** route is
[Shpilka, arXiv:cs/0201001](https://arxiv.org/abs/cs/0201001)
§4, especially Lemma 8 and the determinant test in Lemma 6.
Here a coefficient contraction Z in the E-dimensional supported
matrix space has polar rank \(4\,{\rm rk}\,Z\) at width2, also
in characteristic 2, whereas each product of linear forms
has polar rank ≤2. Thus the output coefficient code
\(\Gamma=W^T\) obeys \({\rm wt}\Gamma(Z)\ge2\,{\rm rk}\,Z\).
A perfect matching gives a nonsingular supported matrix. Choose E
independent coordinates of \(\Gamma\); \(\det Z\) in them is
nonzero of degree N. Keep the variables in any nonzero monomial
(at most N) and set the others zero; the resulting determinant stays
nonzero, so there is an invertible contraction over the infinite
closure with at most N+(q−E) nonzero gate-coordinate coefficients.
It needs at least 2N, giving only **q≥E+N**. Shpilka's stronger
binary dense argument adds a Plotkin packing with degree loss
\(\binom{k}{2}N\) when the rank witness remains N in the masked
space; that loss is not o(N) even for two words (it is o(N²)
in his original parameter regime). The cited direct methods
therefore do not yield the sharp 2N additive term. This is a
specific failed derivation, not an exhaustive priority claim.

**Scope note.** Separately the formal lower extends by homogenization
to any division-free depth with binary multiplication, if a product of
two data-dependent wires is charged: at each gate the degree-two part
is \(u_0v_2+u_1v_1+u_2v_0\), with at most one new data product,
and all other propagation uses constants and linear operations. This
does not extend the lower to Boolean/function-only equality over
\(\mathbb F_2\), product fan-in counted as a single unbounded gate,
or uncharged divisions. It is not a hardware claim. No publication.

