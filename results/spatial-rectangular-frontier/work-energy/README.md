# An exact work–energy incompatibility for dense rectangular matrix multiplication

A formal scalar arithmetic program multiplies dense matrices whose three wire lengths, in decreasing order, are \(x\ge y\ge z\ge1\). Processors are lattice sites in two dimensions. Write \(W\) for the total number of scalar arithmetic gates and \(E\) for the sum of Manhattan lengths of all scalar messages, including recomputation. Assume every raw input is initially available at only its prescribed location, each output is read at its prescribed location, and the number of external entries per site is bounded by a fixed constant. The following holds over **every field**, for arbitrary layouts, divisions, nonlinear intermediates and fixed interactive schedules:
\[
                  W E\ \ge\ c_0(xy)^2 z^{5/4}
\tag{1}
\]
for all sufficiently large \(xy\). The constant depends only on the external density bound; the proof permits unbounded local scratch, arbitrary vacant sites, and direct long-distance messages. This is a lower bound for formal scalar tapes, not arbitrary finite-field pointwise circuits, bit packing or value-dependent addressing. Local arithmetic and remote scalar traffic are measured separately.

Combined with the [folded-array algorithm](../README.md), the **minimum arithmetic exponent among energy-optimal programs** is exactly \(a+b+c/4\) for wire exponents \(a\ge b\ge c>0\): energy-optimal means exponent \(a+b+c\). This differs from the unconstrained exponent for *every* nonsquare positive shape, not just for very thin products. For instance, \(n\times\sqrt n\) by \(\sqrt n\times n\) has unrestricted work \(n^{2+o(1)}\); at energy \(n^{5/2+o(1)}\) it necessarily needs \(n^{17/8-o(1)}\) work, matched by the companion. A further exact-exponent lower below forces energy at least \(n^{11/4-o(1)}\) for this shape if arithmetic work is \(n^{2+o(1)}\). No full interior Pareto equality is claimed.

This is different from the earlier scalar-traffic and cache-capacity frontiers: the penalty is dictated by physical external coordinates, even with unlimited local memory. Primary comparison: [*The Spatial Computer*, §4 and §6](https://arxiv.org/html/2205.04934v2#S4), [*Graph Expansion Analysis for Communication Costs of Fast Rectangular Matrix Multiplication*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2012/EECS-2012-194.html), and [Ballard et al. energy bounds for computational models, §4–5](https://escholarship.org/content/qt4v32d7hh/qt4v32d7hh.pdf) address, respectively, spatial square algorithms/energy-depth, CDAG-specific rectangular scalar traffic, and a different computation/data-transfer energy model with a prescribed operation pattern. The arithmetic comparison uses the [current all-field square and rectangular exponent theorem](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf); [Uznański arXiv:2610.10494v2](https://arxiv.org/abs/2610.10494) is an earlier primary rectangular comparator. Focused 2025–26 arXiv, GitHub and preprint searches found no matching physical work–energy theorem. The exact geometric border-rank/arithmetic exponent connection below is classical (Bini); the exponent theorem itself is not new.

## 1. A finite density law for arbitrary linear output projections

For integers \(r,u,t\ge1\), write \(M_{r,u,t}\) for the tensor of an \(r\times u\) times \(u\times t\) product. A \(d\)-dimensional subspace \(V\subseteq (K^{r\times t})^*\) of output readers gives a tensor \(M_{r,u,t}[V]\) on the same input banks. Over any base field, base change to an algebraic closure and write \(\mathrm{BR}\) for geometric border rank, \(\widetilde R\) for asymptotic rank. Then
\[
           \mathrm{BR}(M_{r,u,t}[V])\ \ge\
           \frac{d}{rt}\widetilde R(M_{r,u,t})\ \ge\
           \frac{d}{rt}(rut)^{3/4}.
\tag{2}
\]
This covers arbitrary output projections, not just coordinate masks.

First pivot the reader coefficient rows in increasing coordinate order \(ti+j\) (using zero-based indices). A one-parameter diagonal rescaling of input rows and input columns multiplies the coefficient of an \((i,j)\)-output by \(s^{ti+j}\). Rescale each echelon row by the inverse of its pivot monomial. In the limit \(s\to0\) the reader rows become distinct coordinate readers; every other surviving entry of an echelon row is of larger weight than that row's pivot. The family has a polynomial limit and is equivalent to the original projected tensor for \(s\ne0\), since weights are sums of independent input-row and input-column weights, and reader rescalings are invertible. Therefore it is enough to lower-bound the geometric border rank of the resulting coordinate output mask \(S\subset [r]\times[t]\), \(|S|=d\).

In the \(k\)-th tensor power of this mask, relabel the row and column coordinates as \([r^k]\) and \([t^k]\), and the contracted index as \([u^k]\). This is precisely full rectangular multiplication with output coordinates retained on \(S^k\). Independent uniform permutations on \([r^k]\) and \([t^k]\) cover any given output position with probability \((d/(rt))^k\). There is a cover of the entire output grid with at most
\[
  m_k=\left\lceil (rt/d)^k\,\bigl(1+k\log(rt)\bigr)\right\rceil
\]
copies, by the union bound on the expected missed positions. The case \(d=0\) is trivial and hence excluded in this formula. Feed each copy the appropriate permuted shared inputs; choose one occurrence of every output. This is an ordinary restriction of the direct sum, with no superposition of contradictory values. Padding or overlapping masks do not raise the rank bound. If \(b=\mathrm{BR}(M_{r,u,t}[V])\), monotonicity and submultiplicativity give \(\mathrm{BR}(M_{r,u,t}^{\otimes k})\le m_k b^k\). Take \(k\)-th roots. The asymptotic geometric border rank equals asymptotic rank over an algebraically closed field by the standard coefficient-extraction theorem; placing the cover argument on tensor powers removes the logarithm completely. For the last bound, take the three cyclic permutations of \(M_{r,u,t}\). Their tensor product is \(M_{rut,rut,rut}\), so \(\widetilde R(M_{r,u,t})^3\ge(rut)^{9/4}\) by the square exponent. All substitutions here are benign scalar tensor restrictions.

## 2. Spatially forced local products

First make the large bank the output (orientation dealt with below). Fix \(b_0\ge1\) bounding the number of entries of each external bank per site. For \(y\ge K=\max(256,16b_0)\), pick \(u=\max(1,\lfloor z/K\rfloor)\) active contracted coordinates, so \(z/(2K)\le u\le y/K\). Other coordinates remain at a formal generic basepoint, not necessarily zero. Set
\[
             s=\max(1,\lceil256E/(xy)\rceil).
\]
Choose a single integer-grid shift and cut into disjoint \(s\times s\) boxes. A random shift puts a given pair of distinct sites in different boxes with probability at most its Manhattan distance divided by \(s\), by the two coordinate-wise separation tests. Thus some shift has total incoming crossings \(\sum_Q H_Q\le E/s\le xy/256\), counting each separated message once at its destination box, no matter how far it travels.

Let \(e_Q\) be the number of prescribed outputs inside the box. On its output edge set write \(d_i,d_j'\) for row and column degrees and let \(F_Q=\sum_i\min(d_i,u)+\sum_j\min(d'_j,u)\). First derivatives restricted to *outside active* \(A\) variables produce a direct sum of generic submatrix ranks over the output rows, and analogously for outside active \(B\) variables over the columns. For row \(i\) that rank is \(\min(d_i,u-a_i)\), with \(a_i\) the number of its active first-input entries inside the box. A generic rectangular submatrix has the maximum possible rank, as verified by its distinct-indeterminate minors. The statement for columns is identical. Every derivative of an output with respect to exterior variables lies in the span of derivatives of the incoming crossing words (propagate the chain rule chronologically), even on repeated interactive crossings. Hence
\[
    F_Q\ \le\ 2H_Q + \#\{\text{inside active input entries}\}.
\tag{3}
\]
There are only \(u(x+y)\le2xy/K\) active input entries overall. Summing \(H_Q+F_Q\) gives at most \(5xy/256\). Call a nonempty output box good if \(H_Q+F_Q\le e_Q/4\); all other boxes together own at most \(20xy/256\) outputs. In particular at least half the outputs are in good boxes.

For a good box, delete output edges incident to a row of degree \(<u\) or a column of degree \(<u\), using the degrees in its original output graph. At most \(F_Q\) edges are lost. Write \(r,t\) for the retained counts of row and column labels, discarding unused ones. Each comes from a heavy label, so \(u(r+t)\le F_Q\) and
\[
                         rt\le (F_Q/(2u))^2.
\tag{4}
\]
The remaining support has at least \(e_Q-F_Q\) entries; it is nonempty.

Use the formal calculation at a common generic basepoint with independent first variations \(A=A_0+\epsilon A'\), \(B=B_0+\delta B'\), where \(\epsilon^2=\delta^2=0\). The variables \(A',B'\) vary only in active contracted coordinates. The mixed output coefficient of \(\epsilon\delta\) is \(A'B'\). Its expansion in a box is a linear combination of mixed coefficients of the \(H_Q\) messages entering the box, plus that box's local degree-two sources. Indeed a mixed coefficient at a gate is the linear basepoint partial derivatives times the operand mixed coefficients, plus the fresh product terms of the two first derivatives. All first derivatives are scalar linear forms on the respective external variation banks, including when input information was originally computed elsewhere. A multiplication has fresh mixed terms \(u_Xv_Y+v_Xu_Y\); a division by \(v\) has
\[
        -v_0^{-2}(u_Xv_Y+v_Xu_Y)+2u_0v_0^{-3}v_Xv_Y.
\]
Thus each multiplication or division contributes at most three separated rank-one products to the local tensor. Linear operations or copies contribute none. At initialization there are no mixed inputs. Follow the actual event order inside the box, treating each arriving mixed coefficient as an independent source regardless of its true origin. This does not assume a temporal ordering of entire boxes.

On the retained outputs, intersect the reader dual with the common annihilator of the \(H_Q\) exterior propagation vectors. The surviving reader space \(V_Q\) has dimension at least \(e_Q-F_Q-H_Q\ge3e_Q/4\). The true mixed output tensor on \(V_Q\) is now computed solely by the fresh local products, so it has ordinary rank at most \(3W_Q\) with \(W_Q\) the number of arithmetic gates inside \(Q\). Set the variation coordinates outside the retained \(r\) rows and \(t\) columns to zero (leave the common basepoint unchanged). The tensor is exactly \(M_{r,u,t}[V_Q]\). The lower (2) and (4), with \(e_Q\le b_0s^2\), imply
\[
 W_Q\ge c_1 e_Q\,\frac{u^{3/4}}{(rt)^{1/4}}
      \ge c_1 e_Q\,\frac{u^{5/4}}{\sqrt{F_Q}}
      \ge c_2 e_Q\,\frac{u^{5/4}}{s}.
\tag{5}
\]
Sum over the good boxes and use \(u\ge z/(2K)\). This yields \(W(E+xy)\ge c_3(xy)^2z^{5/4}\).

To replace \(E+xy\) by \(E\), only \(E=\Omega(xy)\) is needed here. If \(y\ge K\), use single-site boxes, one active index, and (3). For any box \(F_Q\ge e_Q/b_0\) since any nonempty output support gives at least one truncated count and there are at most \(b_0\) outputs at a site. Summing gives \(\sum H_Q\ge(xy/b_0-x-y)/2\ge c_4xy\) with the chosen \(K\). Every inter-site message has length at least one. If \(y<K\), the variable \(B_{11}\) influences all \(x\) prescribed output coordinates \(C_{i1}\), which occupy at least \(x/b_0\) sites. Every such site distinct from the source has incoming communication; hence \(E=\Omega(x)=\Omega(xy)\) for sufficiently large \(xy\). Meanwhile \(W=\Omega(xy)\) (global mixed-jet rank at most \(3W\) and output flattening rank \(xy\)). Bounded \(z\le y<K\) gives (1) also in this exceptional case.

**Rotating a large input into an output costs only constant factors.** If the largest bank is \(A\), temporarily fix \(A=A_0\) to indeterminates in the coefficient field \(K(A_0)\); \(B\) is still a variable input. Run the program and record base values of gates needed in its derivative in the \(A\) direction. None of its common generic denominators vanish. Transpose the linearized program by propagating adjoints in reverse chronological order, adding contributions locally at each source. Each original scalar operation uses only a constant number of operations to evaluate derivative coefficients and adjoint updates; each original scalar message induces one reverse scalar message at the same distance. The transposed linear map is \(D\mapsto DB^T\), with \(D\) given on the original output sites and new output on the original \(A\) sites. The forward evaluation and reverse program thus cost \(O(W),O(E)\), with possibly growing local scratch, allowed in the lower. If the largest bank is \(B\), fix \(B\), and transpose in \(B\) to get \(D\mapsto A^T D\). This rotates the format itself, not just the input labels of a nonlinear tape. The formal fixed tape and its endpoint density hold over the new field. All uses of all-field exponent results therefore remain valid.

## 3. Sharp work endpoint and a stronger interior necessary bound

Let \(x=\lceil n^a\rceil,\ y=\lceil n^b\rceil,\ z=\lceil n^c\rceil\) with \(a\ge b\ge c>0\); put \(G=a+b\). At the energy exponent \(G+c\), (1) forces the work exponent \(G+c/4\), matched by independent size-\(z\) squares in the companion folded layout. Unrestricted arithmetic instead has
\[
             G+\frac{[(a+b)c-ab]_+^2}{4abc}.
\tag{6}
\]
Indeed (6) is the cited exact all-field rectangular exponent. Since \(c\le b\le a\), one has \([a+b-ab/c]_+\le b\le\sqrt{ab}\), with equality throughout only when \(a=b=c\). Thus the work separation is strict on every nonsquare positive shape. The lower is not merely the usual input/output floor or average compute per site.

If the energy budget has exponent \(G+c+\kappa\) with \(\kappa\ge0\), apply the same proof at box side \(s\le n^{c+\kappa+o(1)}\). In good boxes the heavy row and column counts satisfy \(r,t\le F_Q/u\le n^{c+2\kappa+o(1)}\). Also \(r,t\ge u\): by (4)'s preceding sum bound \(r+t\le F_Q/u\), while \(rt\ge e_Q-F_Q\ge3e_Q/4\), so \(\min(r,t)\ge rt/(r+t)\ge3u\). Use the first, stronger inequality in (2) and the uniform rectangular theorem with exponents \(\alpha=\log_n r,\ \beta=\log_n t,\ \gamma=\log_n u\). Its exact formula for \(\widetilde R\) at these literal dimensions follows by applying the theorem to powers \(r^k,u^k,t^k\), or directly using the fixed-shape spectral theorem; no uniform algorithmic constants across boxes are needed. The excess over \(\alpha+\beta\) is
\[
 f(\alpha,\beta,\gamma)=
       \frac{[\gamma(\alpha+\beta)-\alpha\beta]_+^2}{4\alpha\beta\gamma}.
\]
It is nonincreasing separately in \(\alpha,\beta\) when \(\alpha,\beta\ge\gamma\): the positive-part numerator is nonincreasing (its affine slope in \(\alpha\) is \(\gamma-\beta\)) and the denominator is increasing. Consequently \(W_Q\ge c_5 e_Q n^{[(c-2\kappa)_+]^2/(4c)-o(1)}\) uniformly over all good boxes. Summing gives the stronger interior necessary condition
\[
                     \tau\ge G+\frac{[(c-2\kappa)_+]^2}{4c}
\tag{7}
\]
on the work exponent \(\tau\), in addition to the unrestricted rectangular lower. In particular thin shapes with \((a+b)c\le ab\) cannot simultaneously achieve unrestricted work \(n^{G+o(1)}\) and energy exponent less than \(G+3c/2\). The proof does not claim that the transition in (7) is attained at every interior \(\kappa\). The near-\(9/4\) square algorithms are used only for the already matched endpoint and do not implement an unrestricted thin-optimal tape under local energy constraints.

## 4. Replay

Run `set -e -o pipefail; shasum -a256 -c SHA256SUMS; python3 -B verify.py|cmp - verified.json`. The finite checks exercise all output masks in a small grid, exact powered row/column permutations and their ordered coefficients, mixed coefficients through nonconstant division and formal message elimination in several characteristics, and exact rational exponent/strictness ledgers. They supplement the proof rather than sampling an asymptotic lower bound.

