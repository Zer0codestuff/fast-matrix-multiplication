# Exact asymptotic cost of repairing ordinary matrix multiplication input losses

## Result

Let \(T=\langle m,d,p\rangle\) be the ordinary multiplication tensor
over any field. To **lose k directions** on one input means that a
compressed core vanishes on some k-dimensional input subspace,
which can be oblique. On the right input define
\[
       B(m,d,p;k)=\min_{\dim H=k} R(T|_H),\qquad 1\le k\le dp .
\]
Rank is unrestricted exact split bilinear tensor rank.

Let \(\Omega(a,b,c)\) be the ordinary rectangular rank exponent.
Use the same logarithm base throughout and write
\[
 a=\log m,\ b=\log d,\ c=\log p,\ h=\log k,\quad
 x=\operatorname{clip}\big(h/2,[\max(0,h-c),\min(b,h)]\big),\qquad y=h-x.
\]
Then the following finite lower bound has no logarithmic loss:
\[
                         \log B(m,d,p;k)\ge\Omega(a,x,y).
\]
For families whose dimension and loss exponents are \(a,b,c,h\),
the right side gives the **exact exponent**. A balanced,
size-clipped block of physical coordinates is asymptotically
optimal, even among arbitrary linear losses.

For a correction residual \(T-S\) when a core S loses directions
on both inputs or on all three tensor factors, apply the
one-sided law separately, cyclically permuting the ambient
dimensions, and take the largest correction exponent. In
particular, for square side N and equal losses \(N^{\alpha+o(1)}\)
on both inputs, the answer is \(1+\alpha/2+\alpha^2/16\)
for \(0\le\alpha\le2\). Losing N input directions on each side
has exact correction exponent 25/16, not the marginal bound
3/2. This is a repair exponent; the compressed core is not
budgeted. No new ordinary total-rank record is claimed.

## 1. Rank exponents and returned pair labels

Write \(\widetilde R(X)=\lim_j R(X^{\otimes j})^{1/j}\).
For a fixed ordinary rectangle, \(\log\widetilde R(\langle
m,d,p\rangle)=\Omega(\log m,\log d,\log p)\), by the ordinary
tensor-power recursion and padding. Convexity of \(\Omega\)
follows by tensoring rectangles at different relative scales;
it is symmetric by cyclic/transpose symmetry and continuous
by dimension padding and tiling. These facts suffice for our
reduction. The numerical formula above invokes the exact
[ordinary rectangular exponent theorem](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf),
whose scope and formula are also stated in the
[OpenAI Lean documentation](https://github.com/openai/math/blob/main/lean/docs/107.md).
We do not reprove that external theorem.

A pair-wire tensor \(W_{BC}(q)=\sum_{\ell=1}^q
1\otimes e_\ell\otimes e_\ell\) carries a common q-valued label
on just the right and output modes. Its rank is q. If X and Y
satisfy
\[
                      Y\otimes W_{BC}(q)\le X\otimes W_{BC}(q)
\]
by separate linear restrictions, then
\(Y^{\otimes L}\otimes W_{BC}(q)\le X^{\otimes L}\otimes W_{BC}(q)\)
for every L: transform one copy of X at a time and pass the
returned paired label to the next copy. Dropping the last
label yields \(R(Y^{\otimes L})\le q\,R(X^{\otimes L})\), so
\(\widetilde R(Y)\le\widetilde R(X)\). This does not claim
cancellation of a finite scalar rank or provide a free label
at finite size.

## 2. Fill a mask and return the label exactly

Let M be any mask of k matrix entries in the right input;
write \(T_M\) for the corresponding restriction. Bucket
contracted rows by their degrees into powers-of-two ranges.
One bucket retains \(k'\ge k/(1+\lfloor\log_2 p\rfloor)\)
entries. Let it have s nonempty rows, t nonempty columns
and minimum row degree \(\delta\ge k'/(2s)\).

There are q column permutations whose copies of this bucket
cover its whole s-by-t grid, with
\[
                q\le t,\qquad q=O((st/k')(1+\log(st))).
\]
The first bound follows using all t cyclic shifts. For the
second, each uniformly random permutation covers a fixed
position of row i with probability \(d_i/t\); a union bound
over all st positions gives \(q\le\lceil(t/\delta)\log(st+1)\rceil\).
Choose the smaller cover. Counting positions also gives \(qk'\ge st\).

Use only one common left matrix A. Give every desired right
entry to exactly one covering copy and zero its duplicates.
At output bank \(\ell\), undo that copy's column permutation,
then sum. This is a single exact restriction
\[
           \langle m,s,t\rangle\ \le\ T_M\otimes W_{BC}(q).
\]
No decoder depends on the contracted row. This uses a pair
wire, not q independent copies of all three modes.

Put \(t'=\lfloor t/q\rfloor\ge1\). Restrict the full rectangle
to \(q t'\) columns and relabel those columns by a short
column index and a q-valued paired label. This gives exactly
\(\langle m,s,t'\rangle\otimes W_{BC}(q)\). Thus the restriction
above returns the same pair wire when it produces the smaller
dense rectangle, and §1 yields
\[
        \widetilde R(\langle m,s,t'\rangle)\le\widetilde R(T_M).
\]
The returned label can be reused for more copies; it is not
a separately paid label on each independent multiplication.
The area of the recovered rectangle satisfies
\[
       k'/[C(1+\log(st))]\ \le\ s t'\ \le\ k'
\]
for an absolute constant C, using \(t'\ge t/(2q)\) and the
count \(qk'\ge st\).

## 3. Physical mask limit with no asymptotic loss

First take an arbitrary right subspace H of dimension k.
Give right entry (i,j) weight \(ip+j\), beginning at zero.
A row/column diagonal torus sends an echelon basis of H,
after rescaling each vector by its inverse pivot weight, to
its pivot coordinates in the limit. The resulting matrices
are polynomials in the parameter. Relative to a rank-r
algorithm for \(T|_H\), the contracted-row scaling passes
to the left input, the column scaling to the output, and
the pivot rescalings to the right input. This is a Laurent
presentation of length r for a tensor with constant term
\(T_M\), where M contains exactly the k pivots, and with no
negative powers in its sum.

Tensor this fixed presentation j times and extract one
leading coefficient, clearing a common Laurent power first.
Coefficient convolution costs only polynomially many base-field
products per rank term as factor degrees are O(j). Thus
\(\widetilde R(T_M)\le r\) over the original field, including
over finite fields. This is the usual
[Bini exactification principle](https://doi.org/10.1016/0020-0190(79)90113-3)
for a specific torus limit. No assumptions are made about
intersection of H with a full physical rectangle.

Apply the pair-wire construction to \(M^{\otimes j}\), a
mask of cardinality \(k^j\), with left size \(m^j\).
Let \(s_j,t_j'\) denote the recovered dense rectangle's
short dimensions. Its area lies between \(k^j/\operatorname{poly}(j)\)
and \(k^j\), and its shapes fit \(s_j\le d^j,t_j'\le p^j\).
Cancellation and the torus limit prove
\[
       \Omega\big(a,j^{-1}\log s_j,j^{-1}\log t_j'\big)
          \le \log r .
\]
Choose a convergent subsequence of the two normalized short
coordinates. Its limit \(u,v\) has \(u+v=h\), \(u\le b,v\le c\).
Continuity preserves the inequality. The least value of
\(\Omega(a,u,h-u)\) on the resulting interval is attained
at the clipped balance x: it is convex and symmetric about
h/2. This proves the stated finite lower bound, using only
padding, tensor multiplication, and separate linear maps.

## 4. Matching repair and independent loss rates

Choose a physical right block with the clipped-balance
dimensions. Round both widths up inside their actual ambient
integer dimensions; then their product is at least k. The
associated multiplication is the ordinary rectangle with
exponents \(a,x,y\). Asymptotic rounding and lower-order
dimension factors do not change the exponent. Extra
coordinates can be discarded if a loss of dimension exactly
k is desired.

If the core S loses dimensions on two or three factors,
restricting \(T-S\) to each blind subspace separately gives
the respective one-sided lower bounds. Conversely choose
coordinate projections \(P_A,P_B,P_C\) onto optimal blind
blocks, in trilinear notation. Write \(Q_i=I-P_i\) and set
unused \(P_i=0\). The telescoping residual is
\[
     T(P_A,I,I)+T(Q_A,P_B,I)+T(Q_A,Q_B,P_C).
\]
Its complement \(T(Q_A,Q_B,Q_C)\) is a core with the declared
losses. Each summand is a restriction of the optimal
one-sided multiplication and the exponent of the sum is
their maximum. This does not constrain rank of the remaining
core. A decoder loss means a blind subspace of the output
dual, so the same trilinear argument applies.

For squares with \(k=N^{\alpha+o(1)}\), the clipped rectangle
shape relative to N is \((1,\alpha/2,\alpha/2)\). The known
rectangular formula evaluates to
\(1+\alpha/2+\alpha^2/16\), with its continuous value 1
at alpha=0. At alpha=2 this properly gives the known 9/4
square endpoint.

## Prior scope

The new step is **returning** the label when filling a physical
mask, so its cost vanishes under asymptotic rank rather than
being paid for each copy. Arbitrary oblique losses are handled
by a torus degeneration that keeps the exact input dimension.
The complete rectangular exponent is used, not reproved.
This is not a result on the running time of
[fully sparse matrix multiplication](https://epubs.siam.org/doi/10.1137/1.9781611977912.167),
where masks may be input data, nor on lowering the ordinary
square rank itself.

