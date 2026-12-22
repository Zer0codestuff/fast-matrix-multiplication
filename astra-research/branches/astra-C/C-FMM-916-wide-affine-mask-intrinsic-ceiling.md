# C916 · A two-copy direct-sum restriction gives an intrinsic wide-mask ceiling

Let $T_{Q,w}$ be the selected-output matrix multiplication tensor for
$y=ax+b$ over a label field of Q elements with independent width-w data.
It is an integer 0/1 tensor; let the separate data coefficient field F
be arbitrary. Then for ordinary rank, border rank over the algebraic
closure, and indeed asymptotic rank over F,
$$
  \widetilde R_F(T_{Q,w})
       \ \ge\ Q^{3/2}\,
          \widetilde R_F(\langle Q,w^2,Q\rangle)^{1/2}.
$$
With the all-field tight rectangular-exponent theorem of
[Vassilevska Williams, Corollary 2](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf),
this is
$$
 \widetilde R_F(T_{Q,w})\ge Q^{2+\alpha+1/(16\alpha)}
       \qquad\text{if }\alpha=\log_Q w\ge1/4 .
$$
For any fixed $\beta>(2+\sqrt 3)/4=0.9330127\ldots$, taking
$w=\lfloor Q^\beta\rfloor$ therefore forces rank $Q^{3+\epsilon}$
for some $\epsilon>0$ (depending on $\beta$), even over the algebraic
closure. Hence the optimal leading-$Q^3$ product count cannot
continue to widths as large as $Q$ or even to any fixed exponent
above $0.9330127\ldots$. This is an intrinsic asymptotic ceiling,
not a constraint on the C910 or B compiler architecture.

## Exact disjoint rectangle restriction

Write $L=(a,b)$ for physical lines and $P=(x,y)$ for points. The
two-copy tensor, with product lanes paired, is a selected-output
product of width $w^2$: it requests
$((L_1,L_2),(P_1,P_2))$ iff $P_i\in L_i$ for both i. A rectangle of
size $Q$ by $Q$ is given by any two centers $(L_1,P_2)$, with row
set $\{L_1\}\times N(P_2)$ and column set $N(L_1)\times\{P_2\}$.
Every entry in this rectangle is present, and every lane is retained.

Choose centers with the slope of $L_1$ equal to the abscissa of $P_2$
(or any fixed bijection between slope and abscissa). This is $Q^3$
centers. Their row sets partition all row tuples: given $(L_1,L_2)$
with $L_1$ slope a, the unique center point $P_2$ is the intersection
of $L_2$ with the vertical line $x=a$. Their column sets also
partition: given $(P_1,P_2)$ with $P_2$ abscissa x, the unique
center line $L_1$ is the line of slope x passing through $P_1$.
This uses the original exclusion of vertical lines. Thus simply
project the output leg onto the entries in these rectangles (discard
the entries connecting different rectangles). Because the
corresponding row and column variables are disjoint, this is a
**coordinate restriction** to the direct sum of $Q^3$ copies of
$\langle Q,w^2,Q\rangle$. It does not merely count overlapping
rectangles or presume a matrix-product algorithm inside them.

## Asymptotic rank calculation

By Strassen's spectral characterization of asymptotic rank (see
Christandl, Vrana and Zuiddam,
[Universal points in the asymptotic spectrum of tensors](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2019.26)),
a direct sum of s identical tensors X has asymptotic rank exactly
$s\,\widetilde R_F(X)$: each semiring homomorphism in the spectrum
is additive, and the same maximum is taken over each identical
summand. This **is not** an assertion that ordinary tensor rank
is additive on arbitrary direct sums. Monotonicity under
restriction and $\widetilde R_F(T^{\otimes2})=\widetilde R_F(T)^2$
prove the first displayed inequality. The same proof over the
algebraic closure bounds border rank since asymptotic rank there
does not exceed border rank.

Tensor powers of $\langle Q,w^2,Q\rangle$ are the exact fixed-ratio
subsequence $\langle Q^k,w^{2k},Q^k\rangle$, so their asymptotic rank
exponent is at least $\omega_F(1,2\alpha,1)$. Explicitly a smaller
fixed asymptotic rank would yield ordinary rank upper bounds for
a large finite power; iterating that bilinear formula (linear costs
absorbed by the usual tensor-power application of its fixed maps)
and padding to the next subsequence size gives an algorithm
contradicting the rectangular lower bound. For $2\alpha\ge1/2$ that
theorem gives $1+2\alpha+1/(8\alpha)$. At $1/4$ this agrees with
the trivial rectangle exponent 2. Taking the square root after
multiplication by $Q^3$ yields the stated exponent. Solving
$\alpha+1/(16\alpha)>1$ in the permitted range gives the upper root
$(2+\sqrt3)/4$. The integer rounding for $w=\lfloor Q^\beta\rfloor$
perturbs its logarithmic ratio by $o(1)$ and leaves any fixed strict
gap.

Nothing here claims complete sharpness across widths below the
ceiling. The intrinsic additive Koszul lower bound already supplies
$Q^3+Q^2(w-1)$, including in the thin regime. C916 instead provides a
polynomial separation at wide widths *below* $Q$ using the two-copy
restriction and the tight rectangular theorem.

## Finite independent replay

Run `PYTHONDONTWRITEBYTECODE=1 python3 fmm_C916_double_incidence_rectangles.py`.
This exhausts the two row/column partitions, all retained
rectangle outputs, actual masked membership and equal counts for
small prime Q. It tests a label geometry identity; the exact-rank
deduction uses the analytic spectral steps above.
