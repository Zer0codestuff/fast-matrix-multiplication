# The joint arithmetic and memory-traffic exponent for dense rectangular matrix multiplication

23 December 2026.

Let the three index sizes be \(\lceil n^a\rceil,\lceil n^b\rceil,\lceil n^c\rceil\), and put \(A=(a,b,c)\), all entries nonnegative. The machine has \(\Theta(n^\mu)\) fast scalar words, with a sufficient constant capacity when \(\mu=0\). Inputs start in slow memory and outputs finish there. A program is a fixed finite straight-line schedule of field operations and scalar word transfers. It may divide by nonzero formal expressions, use nonlinear intermediates and recompute. It must compute the formal matrix product. The theorem does not cover packing several scalars into one word, comparisons, data-dependent scheduling, or finite-field pointwise correctness in place of formal correctness.

Write
\[
 v(x)=(x_2+x_3,x_1+x_3,x_1+x_2),\qquad G=\max_i v(A)_i .
\]
Let \(\omega(x)\) be the known exact formal arithmetic exponent of the dense rectangular shape \(x\). For \(0\le \mu\le G\), a traffic budget exponent \(\gamma\ge G\) and work budget exponent \(\tau\) are simultaneously feasible, to arbitrary positive exponent slack, **if and only if** there is a componentwise split \(A=B+C\), \(B,C\ge0\), such that
\[
 \max_i v(B)_i\le\mu,\qquad
 \omega(C)\le\gamma-\mu,\qquad
 \omega(B)+\omega(C)\le\tau. \tag{1}
\]
Equivalently, fix the traffic budget and minimize \(\omega(B)+\omega(C)\) over the first two constraints. This is the exponent tradeoff for all exact arithmetic schedules in the stated model, not just nested bilinear algorithms. If \(\mu>G\), the entire problem fits and the pair \((G,\omega(A))\) is optimal. A budget with \(\gamma<G\) cannot even read all input entries and write every output entry.

For example, multiply an \(n^2\times n\) matrix by an \(n\times n\) matrix with \(M=\Theta(n)\). The best traffic exponent is \(73/24\), but at that endpoint the least possible work exponent is \(19/6\). The arithmetic optimum without a traffic constraint is \(25/8\), a strictly smaller exponent by \(1/24\). For square products, the two optima agree.

## 1. Spectral inputs and the epoch identity

We use [Vassilevska Williams, *The exponents for rectangular matrix multiplication are also tight*, Lemma 3 and Section 4](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf). Over each finite field its contact tripod has homogeneous prices on a fixed set of three rays. If the ray lengths are \(r_i>0\), set
\[
 h(r)=\left(\sum_i 1/r_i\right)^{-1},\quad
 S(r)=\sum_i r_i,\quad D(r)=S(r)-h(r).
\]
The shared-label rate is \(D(r)\), and a wire between rays \(i,j\) has price \(r_i+r_j\). Hence for the multiplication tensor with index sizes \(n^{x_i}\) the price is \(v(x)\cdot r\log n\). Its exact exponent is
\[
 \omega(x)=\sup_{r>0}\frac{v(x)\cdot r}{D(r)}. \tag{2}
\]
For \(x_1\ge x_2\ge x_3\) this equals \(x_1+x_2\) if \(x_3\le x_1x_2/(x_1+x_2)\); otherwise it is
\((x_1x_2+x_1x_3+x_2x_3)^2/(4x_1x_2x_3)\). Zero sizes are covered by the first branch or continuity. We also use the published joint convexity of spectral prices along geodesics: [OpenAI, *The matrix multiplication exponent is nine fourths*, §3 and the primary source's background.tex](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/background.tex). On the fixed tripod, for any nonzero tensor \(T\), its price \(H_T(r)\) is a convex, one-homogeneous function of \(r\). It extends continuously when a tip is at the origin.

The price of any three-tensor with side dimensions at most \(s\) is at most \(S(r)\log s\): prepare it at the actual center and move its three legs along wires. Independently, if it has rank at most \(w\), its price is at most \(D(r)\log w\) by restriction from the shared label. The normalized quantity \(\exp(H_T(r)/D(r))\) is additive on direct sums and monotone under restriction.

Cut the program after each \(M\) word transfers. An epoch has at most \(2M\) scalar input ports and at most \(2M\) scalar output ports, including live words at a cut. Counts are upper bounds, so zero ports can be padded. Choose a generic basepoint of the whole rational execution in an algebraic closure, avoiding every nonzero denominator. On inputs \(A_0+xX,B_0+yY\), work in the ring \(x^2=y^2=0\). The initial mixed parts are zero. Assign independent local variables to the incoming words of each epoch. Its outgoing mixed coefficients have the form
\[
 Lm+\beta(\ell_X,\ell_Y),
\]
where \(L\) is the linear derivative at the basepoint, \(m\) is the incoming mixed coefficient bank, and \(\ell_X,\ell_Y\) are the two incoming linear coefficient banks. They are linear maps of \(X,Y\). The mixed coefficients propagate by a chronological linear computation with a new source \(\beta\) at each epoch. In particular the matrix multiplication tensor is a restriction of the direct sum of the epoch tensors \(\beta_j\), each with format at most \((2M)^3\).

An epoch with \(w_j\) arithmetic operations has \(R(\beta_j)\le3w_j\). To see this, run its local mixed computation gate by gate, with zero incoming mixed bank. At an addition or subtraction there is no new bilinear source. At a multiplication the two extra terms are \(u_Xv_Y+v_Xu_Y\). At division \(u/v\), the extra terms are
\(-v_0^{-2}(u_Xv_Y+v_Xu_Y)+2u_0v_0^{-3}v_Xv_Y\).
These are products of local linear forms; the linear mixed propagation just changes their output vectors. This covers characteristic two as written. The same formal argument handles redundant gates and recomputation. An epoch with no bilinear source can be omitted.

The geometric comparisons only need a finite list of polynomial equations: the tensor-cover identity and exact local rank decompositions. For an arbitrary original field, after choosing the basepoint, the finitely many entries in these equations generate a finite-type \(\mathbb Z\)-subalgebra of a field. Reduction at a maximal ideal with finite residue field preserves all these identities, the integral \(0,1\) target, and the declared dimensions and rank upper bounds. Thus we can use the tripod over that finite field. We do not reduce any rational program or its denominators. A specialized zero epoch can also be omitted.

## 2. Lower bound: from arbitrary schedules to a split of three index lengths

For \(x,m\ge0\), let
\[
 K_{x,m}=\{p\ge0 : p_i\le m,\quad p\cdot r\le xD(r)\ \text{for all }r\ge0\}.
\]
The subscript \(m=\infty\) simply omits the coordinate caps. These are compact convex downsets in the nonnegative orthant: \(p_i\le x\) follows by testing \(r=e_i\). Let \(s_{x,m}(r)\) be their support function.

**Local bound.** Suppose a nonzero tensor has side dimensions at most \(n^m\) and rank at most \(n^x\). The price \(H_T(r)/\log n\) has a supporting linear form \(p\) at each \(r>0\), because the price is finite, convex and one-homogeneous. This means \(p\cdot r=H_T(r)/\log n\) and \(p\cdot u\le H_T(u)/\log n\) for all \(u\ge0\). The two bounds in §1 give \(p_i\le m\) and \(p\cdot u\le xD(u)\). Replace negative entries of \(p\) by zero. Indeed, testing the original form at \(u\) with those coordinates set to zero gives the inequality for the changed \(p\), since \(D\) is coordinatewise nondecreasing. Thus
\[
 H_T(r)/\log n\le s_{x,m}(r). \tag{3}
\]
The coordinatewise monotonicity follows by differentiation, \(\partial_iD=1-h^2/r_i^2\ge0\), and continuity.

Two simple properties of these support functions will be used. First, \(s_{x,m}(r)/D(r)\) is nondecreasing and 1-Lipschitz in \(x\). For \(0\le x_1\le x_2\), scale any \(p\in K_{x_2,m}\) by \(x_1/x_2\) to enter \(K_{x_1,m}\). The loss at \(r\) is at most \((x_2-x_1)D(r)\). Second,
\[
 s_{x,\infty}(r)=xD(r).
\]
Indeed \(h(r)=\inf_{\sum_i z_i=1}\sum_i r_i z_i^2\), so \(D\) is convex and one-homogeneous. Its gradient at positive \(r\) is a nonnegative supporting form and gives equality. Continuity extends to zero arms. The support functions also vary continuously in \(m>0\), by the same scaling argument, and at \(m=0\), since the entire set lies in \([0,m]^3\).

Write \(\delta=\gamma-\mu\ge0\). If \(\tau\le\delta\), arithmetic bilinearization and (2) give \(\omega(A)\le\tau\); use \(B=0,C=A\) in (1). Alternatively the same arithmetic lower follows from the rank bound on the whole tape with one block. Otherwise put \(\rho=\tau-\delta>0\). There are at most \(n^{\delta+o(1)}\) epochs since \(\gamma\ge G\ge\mu\). With a bin width \(\epsilon>0\), group epochs whose arithmetic work lies between \(n^x\) and \(n^{x+\epsilon}\). Each bin contains at most \(n^{\min(\delta,\tau-x)+o(1)}\) epochs. There are a bounded number of bins for fixed \(\epsilon\). Apply (3) after accounting for the constant factors in memory and local rank and add normalized spectral values. On taking logarithms, the bin with largest exponent bounds the sum, up to \(o(1)\). Sending \(\epsilon\) to zero gives, for every \(r>0\),
\[
 \frac{v(A)\cdot r}{D(r)}
 \le \sup_{x\ge0}\left\{\min(\delta,\tau-x)+
                   \frac{s_{x,\mu}(r)}{D(r)}\right\}
 =\delta+\frac{s_{\rho,\mu}(r)}{D(r)} . \tag{4}
\]
Only bins with \(x\le\tau+o(1)\) occur. The equality follows from monotonicity below \(\rho=\tau-\delta\) and the 1-Lipschitz property above it. Integer dimensions change the logarithms by \(o(1)\). The same proof applies to a sequence of algorithms with successively smaller positive budget slack by using its limiting exponents. The field specialization in §1 is per schedule, which is sufficient because all right-hand comparisons and constants are field independent.

It follows that \(v(A)\in K_{\rho,\mu}+K_{\delta,\infty}\). To justify that inference, take a separating linear functional if membership fails. For each downset its support on this functional is unchanged by replacing its negative coordinates with zero: erase those coordinates in a maximizing point. The value at \(v(A)\ge0\) can only increase. Then (4), extended by continuity to zero arms, contradicts separation.

Let \(p+q=v(A)\) be a decomposition in these two sets. We can make \(p,q\) satisfy the triangle inequalities without leaving their sets or changing the sum. In detail, suppose \(p_i>p_j+p_k\) and let \(d=p_i-p_j-p_k\). Since \(p+q\) is a triangle, \(q_j+q_k-d\ge q_i\). Increase \(p_j,p_k\) by a total \(d\), taking it from \(q_j,q_k\). The new \(p\) is a degenerate triangle with largest entry \(p_i\). Its associated rectangle has one zero edge exponent and by (2) its exponent is \(p_i\); because \(p_i\le\min(\rho,\mu)\), it remains in \(K_{\rho,\mu}\). The new \(q\) stays in its downset. If \(q\) was already a triangle, choose the remaining \(q'_j,q'_k\) with sum \(L=q_j+q_k-d\) and difference at most \(q_i\). This is possible under the caps \(q_j,q_k\): both caps are at least \((L-q_i)/2\) by the old triangle inequalities, and they sum to at least \(L\). The new \(q\) is then also a triangle. If both originally failed, repair one, then repair the other while preserving the first. The same argument for \(q\) uses its bound \(q_i\le\delta\) and no finite coordinate cap.

For a nonnegative triangle vector \(p\), the unique nonnegative vector \(B\) with \(v(B)=p\) has \(B_i=(p_j+p_k-p_i)/2\). Apply this also to \(q=v(C)\). Invertibility of \(v\) gives \(A=B+C\), and (2) gives \(\omega(B)\le\rho,\ \omega(C)\le\delta\). This is slightly stronger than (1), which only bounds their sum. To get the advertised necessary and sufficient version it is simplest to state the lower certificate as
\[
 \omega(C)\le\delta,\qquad \omega(B)\le\tau-\delta. \tag{5}
\]
This proves necessity. Section 3 proves sufficiency directly with (1).

## 3. Upper bound: typed blocks, without commuting their products

For a split in (1) tile the three matrix indices at the physical sizes \(\Theta(n^{B_i})\) and pad the final partial blocks by zero. If a positive exponent occurs, use a small constant in its physical size so the relevant blocks and linear workspace fit the available fast memory. Every outer left block has one fixed rectangular shape, every outer right block a second shape, and each product and output a third shape. Lift a near-optimal exact bilinear outer algorithm for \(C\) to these blocks. The inputs to its bilinear products are linear combinations with central field scalars, and the products have the same left-right order as the scalar identity. Its correctness follows by expanding the scalar coefficient identities; no commutation of blocks is used. Each outer operation moves \(O(n^\mu)\) words. Its product gate costs \(n^{\omega(B)+o(1)}\) field operations inside cache, while linear operations cost at most this because \(\omega(B)\ge\max v(B)_i\).

For completeness, near-optimal arithmetic for the inner blocks can use linear space in the sum of their three mode sizes. Choose one fixed rectangular bilinear base via (2) and recurse on it, evaluating the children one at a time and accumulating each output block. Use ceil splits at every node rather than allocating all the recursion padding. The mode sizes shrink geometrically until constant; for a zero index exponent that index has size one throughout. The live arrays along a branch sum to a constant multiple of the physical mode sizes. Choosing memory and tiling constants accordingly gives the claimed bounds to arbitrary exponent slack. Therefore the required exponents are at most \(\mu+\omega(C)\) and \(\omega(B)+\omega(C)\). This proves sufficiency of (1). For \(\mu>G\) use the same local space bound with no outer recursion.

## 4. Incompatibility at the I/O optimum

Suppose \(B_0=(\mu/2,\mu/2,\mu/2)\le A\) and \(C_0=A-B_0\) has a positive arm optimizer \(r>0\) in (2), i.e. it is in the strict nonflattening case. Set \(\delta_0=\omega(C_0)\). The I/O-only argument bounds each epoch's price by \(\mu S(r)\log n+O(1)\), so (using \(v(A)=v(C_0)+(\mu,\mu,\mu)\)) the required traffic exponent is at least \(\mu+\delta_0\). The split \(B_0+C_0\) reaches it.

At this optimal traffic exponent, the lower certificate (5) gives \(p+q=v(A)\) and \(q\cdot r\le\delta_0D(r)\). But the total price is exactly \(\mu S(r)+\delta_0D(r)\) by the choice of \(r\). All \(p_i\le\mu\), and each \(r_i>0\), hence \(p_i=\mu\) for every \(i\). Thus the least work exponent at the traffic optimum is
\[
 \omega(C_0)+\omega(B_0)=\omega(C_0)+9\mu/8 .
\]
If \(\mu>0\) and \(C_0\) is nonsquare, this is strictly above \(\omega(A)\). Indeed (2) attains its maximum on the compact nonnegative section \(S=1\); equality in subadditivity would require an optimizer for both \(B_0\) and \(C_0\). For \(B_0\) the unique optimizer is the equal-arm ray by the harmonic mean inequality. At an equal-arm optimizer of \(C_0\), stationarity along \(S=1\) forces its three wire weights equal, because \(D\) has zero first derivative along that section there. This would make \(C_0\) square.

The numerical exponents in the opening example use \(A=(2,1,1)\), \(B_0=(1/2,1/2,1/2)\), \(C_0=(3/2,1/2,1/2)\). The last two arithmetic exponents are \(9/8\) and \(49/24\).

## Prior and replay

[Graph expansion for fast rectangular matrix multiplication](https://arxiv.org/abs/1209.2184) bounds schedules of classes of known recursive graphs. [Rank expansion for nested bilinear algorithms](https://arxiv.org/abs/2107.09834) assumes a nested bilinear construction and excludes recomputation. [I/O-optimality for hybrid algorithms](https://doi.org/10.4230/LIPIcs.ISAAC.2019.33) treats specified hybrid Strassen-like square programs. [The I/O complexity of attention](https://proceedings.mlr.press/v235/saha24a.html) studies attention; its small-cache matrix-multiplication comparison is not an exact exponent tradeoff for all formal rectangular tapes. The recent primary [rectangular exponent paper](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf) supplies the contact geometry and arithmetic optimality, not the joint work-and-traffic theorem. Fresh GitHub, arXiv and 2025–26 searches found no earlier proof for the model stated here.

Run `python3 -B verify.py`. The finite checks exercise the rational optimization identities, the triangle repair and the bin maximization. They are not a numerical substitute for the spectral theorem or the proof.
