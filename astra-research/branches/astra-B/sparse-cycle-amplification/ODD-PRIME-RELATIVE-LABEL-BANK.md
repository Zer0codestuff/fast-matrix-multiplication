# Relative-label banks across incompatible label characteristics

**Theorem.** Fix any positive data characteristic M and any
\[
  0<\alpha<{\log_2(4/3)\over 2+\log_2(4/3)}=0.1718555\ldots.
\]
For every outer size N sufficiently large and uniformly over
\(1\le w\le N^\alpha\), ordinary dense \((N\times w)(w\times N)\)
has an explicit exact bilinear circuit over any associative unital
ring of characteristic M using \(N^2+O_{\alpha,M}(N^{2-\eta})\)
ordered data products for some \(\eta>0\). Its coefficients can
be chosen in the prime subring \(\mathbb Z/M\). For characteristic
\(2^m\) the stronger range \(\alpha<\frac12\log_2(4/3)\) of the
C903 lift of the binary theorem is separate and unchanged. This
note extends the odd and mixed characteristic range of the prior
full-monomial bank (\(\alpha<0.138345\ldots\)), not its arbitrary-ring
signed-ternary variant. There is no characteristic-zero scope,
total arithmetic claim, full square result, or literature priority
claim here.

## 1. One field can host a constant number of partial matching tapes

Fix prime-power characteristic \(p^m\), and use C903's ordinary
private trace tape on \(F_q\), \(q=p^d\), with d restricted to
multiples \(R a\) where p does not divide \(R a\). For any
desired \(\beta<1\), R can be chosen fixed and coprime to p with
\(\beta<1-1/R\); then the fixed exponent list of length \(w\le q^\beta\)
and common interpolation module have size
\(D=O_{\beta,p,m}(q^{1-\delta})\) for some \(\delta>0\).
Two disjoint helper sets \(S_0,S_1\) of size D exist eventually.
For example choose intervals of D consecutive powers of a primitive
residue element, with Teichmüller lifts: the evaluation matrices
are transposed Vandermondes, of unit determinant. This argument
does not require D to be the size of the actual binary residual span.

For **any injectively labeled subset** \(T\subset F_q\) of k'
genuine positions, use one tape on \(T\setminus S_0\) with
eval set \((T\setminus S_0)\cup S_0\) and a second on \(T\cap S_0\)
with eval set \((T\cap S_0)\cup S_1\). Their helper interpolation
uses the same translated residual identity on the smaller point
sets; target and helper are disjoint in each tape. They cover T
once and charge at most \(k'+2D\) gates (omit any empty tape).
Their input factors, normalization and zero-pole conventions
depend on no omitted positions. Shared-bank gates are priced
below, not free.

Let \(k=2^\ell\) be the actual coset size from the usual binary
outer code; write its codeword indices as \(b\in\{0,1\}^\ell\),
also embedded in \(F_p^\ell\). Choose \(q\) within constant
multiplicative factors of \(k^\lambda\) for any fixed \(\lambda>1\).
We need not identify the entire binary group with any additive
group in Fq. Instead use a fixed list of \(F_p\)-linear maps
\(T_j:F_p^\ell\to F_q\), each injective on its own class U_j,
which partitions the binary labels.

For a current leftover subset of s labels, choose a uniform random
linear map by choosing the images of the standard basis vectors
independently in Fq. For two distinct binary labels the difference
is nonzero in \(F_p^\ell\), including p=2, so the collision probability
is exactly 1/q. Keep one label per distinct image. The number of
unkept labels is no larger than the number of colliding unordered
pairs, so some map leaves at most \(s^2/(2q)\) labels. Find a map
deterministically by conditional expectation: expose each basis
image in turn, try the q possible values, track pair-collision
probability 0 or 1 when no nonzero coefficient at an unexposed
position remains, and 1/q otherwise. The finite construction is
independent of input data and meets the stated exact upper bound.

For large k, \(q\ge k^{1+\epsilon}\) for a fixed
\(0<\epsilon<\lambda-1\). Starting from \(s_0=k\), induction gives
\(s_i\le k^{1-(2^i-1)\epsilon}\). Take any fixed j with the exponent
negative, so \(s_j=0\). This is a constant number of maps/classes
dependent on \(\lambda\), not on k. The *same* classes, maps and label
exponents are used in each genuine matching. The class accepted at
stage j is labeled by \(T_j\) with no further relabeling thereafter.
All k positions are covered once; private cost is
\(k+O_{\lambda,p,m}(D)=k+o(k)\) once \(\lambda(1-\delta)<1\).
Class sets need not be subgroups or structured subsets.

## 2. A signed binary-index difference gives fewer literal bank keys

Keep the binary outer grid \(N_0=2^L\), injective generator
\(g:F_2^\ell\to F_2^L\), and good differences t with t & g injective.
For a matched coset reference a0, physical row and column of labels
b,b' are
\[
     x=a_0+t\&g(b),\qquad y=a_0+t\&g(b')+t.
\]
Only pairs from the same class and then the same helper tape occur
as bank crossings; no cross-class product is needed. Write
\(z=b+b'\in F_2^\ell\), nonzero. The physical difference
\(v=x+y=t\&(1+g(z))\) still vanishes on the support of \(g(z)\).
For a fixed z there are at most \(N_0^2 2^{-\mathrm{wt}(g(z))}\)
ordered physical pairs.

Unlike the char-two bank, we do not assert that relative tape
label \(T_j(b')-T_j(b)\) is determined by z alone. It equals
\(\sum_{h:z_h=1}\varepsilon_h\,T_j(e_h)\) with signs \(\pm1\),
so has **at most \(2^{\mathrm{wt}(z)}\)** possible values d0
for that same z in class j. This bound holds without independence
of the signs and without a lift of the binary group to the odd
field. At evaluation point a, set \(u=a-T_j(b)\). The second
point difference is \(u-d_0\). Consequently the input forms of
the crossing are exactly the C903 lane forms on physical row x at
u and on physical column y at \(u-d_0\), including their literal
zero pole rules. They depend on \((x,y,j,z,d_0,u)\), not on the
reference, chosen t, which helper sub-tape is used, or any decoder
coefficient. One may charge this entire superset of literal keys;
both signs are considered, and no unsigned relative label
substitution is made. As a result the bank price is at most
\[
  (\#\text{classes})\,qN_0^2
  \sum_{z\ne0}2^{\mathrm{wt}(z)} 2^{-\mathrm{wt}(g(z))}.
\]
Bad differences are computed classically, still at cost
\(\le wN_0^2\sum_{z\ne0}2^{-\mathrm{wt}(g(z))}\), safely bounded
by the same weighted ledger since w≤q. This computes each desired
output on bad t once and never mixes it with a private matching.

## 3. Weighted generator selection and parameters

Select a **systematic** binary generator \(g(z)=(z,h(z))\):
the initial \(\ell\) physical bits are exactly the binary tape index.
Then
\[
  \sum_{z\ne0}2^{\mathrm{wt}(z)}2^{-\mathrm{wt}(g(z))}
            =\sum_{z\ne0}2^{-\mathrm{wt}(h(z))}.
\]
Thus every possible sign on a crossing index bit is paid by a
forced-zero physical difference bit, and the total remaining bank
enumerator involves only the \((L-\ell)\) parity columns, not w or
all of the first factor normalized separately. If h is a uniform
linear map, each nonzero z has uniform \(h(z)\). The expectation
of this new enumerator is \((2^\ell-1)(3/4)^{L-\ell}\).
Use conditional expectations by exposing columns of h; a free
column contributes 3/4 in every term, and a fixed one contributes
1 or 1/2. The systematic part makes g injective regardless of h.
This is not a claim that code and field addition coincide. For
comparison, if all physical bits are random instead, the expected
index-weighted enumerator is \((3^\ell-1)(3/4)^L\), yielding only
the weaker inverse rate denominator \(1+\log_2 3\).

Put \(c_0=\log_2(4/3)\). Fix α as stated. First choose
\(\alpha<\tau<\gamma<c_0/(2+c_0)\) and then
\(\tau/\gamma<\beta<1\), obtaining \(\delta>0\) from the private
tape for fixed p,m. Only *then* choose \(\lambda>1\) close enough
to 1 that both \(\lambda(1-\delta)<1\) and
\(\gamma(\lambda+1+c_0)<c_0\). For grid side \(N_0=2^L\),
set \(\ell=\lfloor\gamma L\rfloor\) and choose \(d=Ra\)
coprime to p with \(d\log_2 p=\lambda\ell+O_{p,R}(1)\).
The gap between allowed d values is bounded for fixed p,R.
Thus for all \(w\le N_0^\tau\) eventually \(w\le q^\beta\).
All three overheads (relative to \(N_0^2\)) are power-saving:
\[
  D/k=O(k^{\lambda(1-\delta)-1}),\qquad
  q2^\ell(3/4)^{L-\ell}=O(N_0^{\,\gamma(\lambda+1+c_0)-c_0}),
  \qquad
  w2^\ell(3/4)^{L-\ell}\le q2^\ell(3/4)^{L-\ell}.
\]
Constant class-count factors can depend on p,m,α. For integer N
tile the outer axes, as in the trace-lane theorem, with the largest
dyadic \(N_0\le N^\kappa\), any \(\alpha/\tau<\kappa<1\);
do not split/pad the inner width. This preserves a strict
power-saving uniformly in all requested widths.

For composite M write its prime-power components. Build the
circuits on the same variables, pad gate lists to the maximal
component gate count, and combine every coefficient by CRT in
\(\mathbb Z/M\). Each gate and output reduces to its prescribed
component, so all ordered polynomial coefficients hold in the
prime subring and hence in the data ring. The number of gates is
the **maximum**, not sum, of the component counts, with the
smallest fixed η. No descent of rank through multiplicative
algorithms in an extension is used.


**Prior-art correction.** [Uznański, 16 December 2026](https://github.com/izulin/thinmatmul), Theorem 1.1, already states a stronger dense result for every fixed thin-width exponent below 1/2, with both a leading-one product count and quadratic total operations over arbitrary rings. This local dense construction is an alternative, not a global improvement. Lee is only a comparison to that specific older theorem.

## Replay and comparison boundaries

Run PYTHONDONTWRITEBYTECODE=1 python3 replay_odd_prime_relative_label_bank.py.
The independent finite fixture uses F81 with odd prime data F3,
16 binary labels, deliberately one true label collision in the
first additive map (classes of sizes 15 and 1), two disjoint
Vandermonde helper intervals, both helper tapes and a systematic
generator. It checks every local diagonal coefficient, explicit
signed index differences and literal bank-factor reuse, and all
4,096 dense outputs on genuinely noncommuting \(M_2(F_3)\) data.
The small parameters are a correctness replay, not an actual
product-count win. Separately AUDIT-C903-ODD-PRIME-LIFT-REPLAY.json
checks the needed C903 translation and exponent folding in odd
prime-power characteristic independently; no CRT example is
required by that formal coefficient assembly.

For comparison, [Lee v2](https://arxiv.org/html/2612.07975v2)
proves quadratic-order bilinear rank across all fields through
a close polynomial thin-width exponent, not this leading
coefficient assertion. Theorems for fixed positive characteristic
with leading coefficient 1 and quadratic-order results across all
fields are different claims. The work stays local and does not
assert wider literature priority.
