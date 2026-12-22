# Finite palettes of direction products, and packing signed roles at one place

**Theorem (analytic; fresh audit requested).** For every sufficiently
large \(Q=2^m\) respectively \(3^m\), all \(Q^3\) prescribed line–point
outputs \(y=ax+b\) of width at most \(Q^{1/340}\) respectively
\(Q^{1/510}\) have an exact signed-ternary circuit over **every
associative unital data ring**, using \(Q^3+O(Q^{3-\eta})\) ordered
products for a fixed \(\eta>0\). This is an upper bound for the
physical affine mask, not the dense product, total arithmetic, or
an optimal rate. The label field is separate from the data ring.
All \(m\) are covered; neither square-order padding nor a chosen
subsequence is used.

The same matching and bank architecture as
RR-COUPLED-BANK-AND-BINARY-POLAR-INTERCEPT.md applies. The two
changes below are independent: replace one prescribed field
product of the two displacement directions by a **constant
palette** of allowed products, and (in the ternary case) represent
the two nonzero-symbol roles in different linear coordinates of a
single place instead of in two physical places.

## 1. Uniform small product palette for affine fibres

Let \(K=\mathbb F_{p^m}\). For each projected type \(t\), let
\(H_t\subseteq K\) be a nonempty affine \(\mathbb F_p\)-subspace
of common codimension \(c\), and \(S_t=H_t\setminus\{0\}\).
Assume \(3c\le(1-\delta)m\) for some fixed \(\delta>0\).
There is a subset \(U\subset K^\times\) of at most
\(\lceil 2/\delta\rceil+1\) elements, independent of \(t\), with
\(U\cap (S_t S_t)\ne\varnothing\) for every \(t\), provided the
number of fibres is at most \(|K|\).

Here is the quantitative estimate in full. Fix a fibre and
write \(Q=|K|,L=Q-1,N=|S_t|\). For any nontrivial multiplicative
character \(\chi\), extend by \(\chi(0)=0\). Additive Fourier
expansion of the affine-subspace indicator uses its \(p^c\)
annihilator characters with coefficients of modulus \(p^{-c}\).
Its zero-frequency Gauss sum is zero, every other Gauss sum
has norm \(\sqrt Q\); hence
\(\left|\sum_{s\in S_t}\chi(s)\right|\le\sqrt Q\).
These elementary Gauss facts follow from character orthogonality:
expand the squared modulus of
\(\sum_{x\ne0}\chi(x)\psi(x)\), substitute \(x=z y\); the inner
sum over \(y\ne0\) is \(Q-1\) for \(z=1\) and \(-1\)
else when \(\psi\) is nontrivial. The remaining nontrivial
multiplicative character sums to zero, giving \(Q\).

For uniform \(u\in K^\times\) let
\(D_t(u)=\#\{(s,r)\in S_t^2:sr=u\}\), counting ordered pairs.
Multiplicative convolution and Parseval give
\[
  \mathbb{E}D_t=\frac{N^2}{L},\qquad
  \mathrm{Var}(D_t)=L^{-2}\sum_{\chi\ne1}
        \left|\sum_{s\in S_t}\chi(s)\right|^4
        \le \frac{QN}{L}.
\]
Thus
\[
  \Pr[D_t(u)=0]\le\frac{QL}{N^3}
             \le O(Q^{-\delta}).
\]
Choose the stated constant number of independent uniform u's,
union-bound over at most Q types. One can make this fully
deterministic by choosing at each step a value u hitting the
most of the remaining fibres: the bad-fraction upper bound
reduces the number of unhit fibres by this factor. Setup can
find the product witnesses by exhausting finite fields and
linear constraints. No asymptotic setup-runtime claim is needed
for the product-count theorem.

For each type fix one such u and a pair \(s,r\in H_t\) with
\(sr=u\). Use \((a_i,x_i)=(a_0+s v_i,x_0+r v_i)\) and
\[
 b_i=\beta-sx_0v_i+u h(v_i),\qquad y_i=a_i x_i+b_i
\]
where \(h(v)=-v^2/2\) in odd label characteristic and \(h(v)=g(v)\)
in binary (the original polarized quadratic in the chosen binary
basis). For any crossing \(i,j\) and \(\lambda=v_j-v_i\),
\[
 y_j-a_i x_j-b_i
      =u\big[\lambda v_j+h(v_j)-h(v_i)\big].
\]
This follows by substituting the two slope and abscissa shifts;
the \(\lambda s x_0\) terms cancel exactly. Thus in odd
characteristic there is one offset \(u\lambda^2/2\), and in
binary there are at most \(2^{\mathrm{wt}(z)}\) offsets for
relative basis-index z, for each fixed u. A union over the palette
multiplies the coupled bank by only a constant. Because both s
and r are from the same fibre, the identical limited RR residue
multiplication still gives \(\pi(sv)=\pi(rv)\) for \(v\in V\).
So their cosets still partition each type fibre, and varying β
still covers all independent intercepts exactly once. For
each t choose the displacements *once*, not once per crossing;
otherwise these cosets would not partition the operator.

## 2. Two signed roles in one ternary place

At each chosen degree-six place split its six-dimensional
residue space over F3 into two three-dimensional **linear**
subspaces; use the two coordinate projections as the \(+\) and
\(-\) roles. The lift \(v\in L(B)\) of the code vector \(c_v\)
has residue \(c_{v,i}\in F_3\) at place i. Thus projection of the
limited RR product by v multiplies **both** role coordinates by
\(c_{v,i}\), regardless of whether the projected subspaces are
fields (they need not be). The raw evaluation is once per place,
then the splitting is an invertible linear identification of
its six coordinates. Impose at i the common fibre constraint
\[
  \operatorname{ev}_i(s)_+=\operatorname{ev}_i(r)_+=-t_{i,+},
  \qquad
  \operatorname{ev}_i(s)_-=\operatorname{ev}_i(r)_-= t_{i,-}.
\]
For \(c_{\lambda,i}=1\), the \(+\) block of crossing type
\(t+\pi(r\lambda)\) vanishes; for \(-1\) the \(-\) block
vanishes; zero imposes no condition. In a uniform physical
type the block codimension is 3 per nonzero symbol, with
no independence assumption about 2 simultaneous roles of the
same symbol (only one applies). The expected signed bank,
relative to \(Q^3\), is now bounded by a constant times
\[
 w^2(3^d-1)((1+2/27)/3)^n,
\]
again using per-relative-label charging and an unrestricted
uniform ternary generator on d symbols over n coordinates.
As before it can be chosen by columnwise conditional
expectation, and a final weighted enumerator <1 ensures
injectivity.

## 3. Constants on the original two refined towers

Use the prior degree-\(p\) refinements with \(r_0=4,27\);
the next genus is at most \((p+o(1))g\). Full constants,
degree-m place E and an independent uniform type quotient are
exactly as in RR-REFINED-TOWER-BINARY-TERNARY-AFFINE-MASK.md.
If degree of the sum of all role places is \(G\), take
\(B=(G+2g-1)P_\infty,\ A=(m-1)P_\infty-B\).
Both have surjective evaluation at these places by subtracting
the complete place divisor; \(L(A+B)\) injects at E.
The fibre codimension is \(c=2G+3g-1\).
Extend the evaluation on \(L(A+B)\) linearly to \(K\)
for defining the projected type, using it on products \(sv,rv\)
only where it agrees with RR multiplication.

- **Binary.** There are \((3/4-o(1))g\) degree-four
  places. Take \(n=\lfloor.74g\rfloor,\ G=4n\), and the last
  refined genus \(g\le m/27\). Its next genus at most
  \(2.02g\) gives \(g>m/54.54\). Thus \(3c\le26.76g-3<m\)
  with fixed linear slack. Use the same binary systematic
  parity and palette-adjusted polar price as before, with d
  the largest even integer \(\le .437 n\). Its signed bank
  factor \(2^d(9/8)^d(17/32)^{n-d}\) decays exponentially
  in n: \(.437<\log_2(32/17)/(1+\log_2(9/8)+\log_2(32/17))\).
  The private threshold satisfies
  \(d/2\ge (.437)(.74)m/(2\cdot54.54)-O(1)>m/340+\Omega(m)\).

- **Ternary.** In fact there are \((26/6-o(1))g\)
  degree-six places. Over F729 the old split locus with
  nonzero trace has at least \(26\cdot27^j3^h\) points at
  the refining stage h after level j. Within this locus,
  an F27-rational original chain branches at most once
  per step (trace \(2x\)), and an F9-rational chain branches
  at most 3 times (kernel of \(x^3+x\)). There are at most
  27 or 9 starting values respectively. All coordinates
  in these split chains are regular and have nonzero
  trace. A bounded number h of intermediate steps increases
  these counts by at most \(3^h\). The proper subfields of
  F729 are covered by F27 and F9, so only \(o(27^j3^h)\)
  of the split places can have smaller degree; divide the
  remainder by six and use \(g\le 27^j3^h+1\).
  Take \(n=\lfloor4.3g\rfloor,\ G=6n\), and last genus
  \(g\le m/165\), hence \(g>m/499.95\) from next genus at
  most \(3.03g\). So \(3c\le163.8g-3<m\) with slack.
  For d the largest even integer \(\le .466 n\),
  \(3^{2d}((1+2/27)/3)^n\) decays exponentially, since
  \(2\cdot.466<\log_3(81/29)\).
  The private threshold satisfies \(d/2\ge
  (.466)(4.3)m/(2\cdot499.95)-O(1)>m/510+\Omega(m)\).

Use the prior signed private tape \(k+(w-1)\sqrt{k}\) with
\(k=p^d\), valid \(w\le\sqrt k+1\), and scale by the number
of physical matchings \(Q^3/k\). With the strict private-width
slack and the strict weighted-bank slack, the relative excess
decays by a fixed power of Q. A bank key remains a literal
physical ordered crossing lane monomial. It is not a product
of values in the label field; u appears only in the label
routing table.

## Exact finite replay

Run `PYTHONDONTWRITEBYTECODE=1 python3 replay_rr_product_palette.py`.
The genus-zero fixtures use a genuine degree-m evaluation
field, exact small residue places and a code of two coordinates.
The checker exhausts ordered fibre products through symmetry,
checks both multiplicity variance and uncovered-product bounds
as integer inequalities, then selects palettes excluding 1.
The old singleton product {1} leaves 1 of 8 binary and 79 of
81 ternary types unhit; the chosen palettes cover them all
with 1 and 25 scales respectively. The toy codimensions are
outside the asymptotic c<m/3 hypothesis, so these finite
palette sizes are not estimates of its asymptotic constant.
Together the fixtures check 1,522 residue-product identities,
29,640 physical cross terms, and 3,805 ordered M2(Z) outputs
with literal reused bank keys and both packed roles. Counts
and defining polynomials are in the replay JSON; the finite
check is not a replay of the asymptotic tower estimates.
