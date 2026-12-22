# Expurgated code banks and a multiplicity ceiling for binary selectors

**Scope.** The upper here refines the arbitrary prescribed-mask
theorem DENSE-ARBITRARY-MASK-NEAR-ONE.md at tiny lane exponents.
The lower concerns *full-relative crossing type banks* in the
binary affine-selector architecture, not arbitrary bilinear rank.
No new dense exponent or claim against all nonlinear algorithms.

## 1. Expurgating atypical low weights

Let the code \(C\subset\mathbb F_2^L\) have dimension d even,
\(d/L\to\rho\), and \(\Psi=\sum_{c\ne0}2^{-\mathrm{wt}(c)}\).
Write \(H_2\) for the binary entropy. For any
\(\xi\in[1/3,1/2)\) with \(\rho+H_2(\xi)<1\), there exists a
code with no nonzero message of weight \(<\xi L\) and
\[
  \Psi\le
  2(L+1)\,2^{(\rho-1+H_2(\xi)-\xi+o(1))L}.
\]
For a uniform random generator and fixed nonzero message,
the codeword is uniform in \(\{0,1\}^L\). By union bound, the
expected number of low weights is at most
\((L+1)2^{(\rho-1+H_2(\xi)+o(1))L}=o(1)\).
The expected contribution from all weights at least \(\xi L\)
is bounded by the displayed expression without factor 2:
use entropy for each binomial coefficient and that
\(H_2(x)-x\) is nonincreasing at \(x\ge1/3\).
Markov and the union bound give simultaneous success (a
kernel word has been forbidden). For deterministic setup,
use conditional expectation of the sum of the **integer**
low-weight count and the normalized truncated weighted count,
scaled so the initial value is <1; conditional averages
are binomial tails for each nonzero message with its current
fixed count of ones as columns are exposed. These are
polynomial-size exact rational computations when \(2^d\)
is polynomial in the tile dimension.

Thus the limiting achievable exponent of \(1/\Psi\)
on the dense side \(2^L\) is
\[
 b(\rho)=\begin{cases}
 H_2^{-1}(1-\rho)\text{ on }[0,1/2],
 &0<\rho\le1-H_2(1/3),\\
 c_0-\rho,&1-H_2(1/3)<\rho<c_0.
 \end{cases}
\]
The two branches agree at the join; the low-rate branch uses
\(\xi\) approaching \(H_2^{-1}(1-\rho)\) from below. Any
fixed strictly smaller exponent is available. The upper
applies with no new lift or correction identity:
in DENSE-ARBITRARY-MASK-NEAR-ONE.md replace \(c_0-\theta\)
by \(b(\theta)\) in the bank and bad-type cost.
A sufficient open regime at \(\beta>0\) is
\[
  0<\frac{2\beta}{1-\epsilon}<c_0,\qquad
  \epsilon+2\beta <
       (1-\epsilon)b\left(\frac{2\beta}{1-\epsilon}\right).
\]
Indeed use the strictly interior macro sizes \(\kappa<1-\epsilon\),
small clone overhead exponent \(\lambda>0\), tile exponent
\(\gamma<1\) close to 1, and code rate \(\rho>2\beta/(\gamma\kappa)\),
so the unchanged private width and bank excess decay
polynomially. Letting \(\beta\downarrow0\) permits every
\(\epsilon<1/3\), rather than \(c_0/(1+c_0)\).
For a concrete additional region,
\(\epsilon=5/16,\beta=1/1000\) works: take
\(\xi=.46\) and \(\rho\) slightly larger than
\(2\beta/(1-\epsilon)\). One has
\(\rho+H_2(.46)<1\) and
\((1-\epsilon)(1-H_2(.46)+.46-\rho)>\epsilon+2\beta\).
All claimed counts are on prescribed masks without promises on
omitted outputs and in every associative unital data ring.

## 2. Linear-selector ceiling at vanishing rate

Let the label vectors t range over \(\mathbb F_p^m\) and the
relative index c over \(\mathbb F_p^d\). Consider a globally
bilinear selector: \(L_c(t)=A_c t\) where \(A_c\) depends
linearly on c and \(A_0=0\). The crossed projected type map
is \(t\mapsto (I+A_c)t\). Then
\[
 \mathbb{E}_{c\in\mathbb F_p^d}
          \dim\ker(I+A_c)\le \frac{m}{p}.
\]
In fact \(f(c)=\det(I+A_c)\) is a polynomial of degree ≤m
with \(f(0)=1\). Its multiplicity at any c is at least the
nullity there: apply constant invertible row operations
at c, so that exactly that many rows have no constant
term, then every determinant monomial contains at least
that number of positive-degree factors. The multiplicity
Schwartz–Zippel bound of
[Dvir–Kopparty–Saraf–Sudan](https://arxiv.org/abs/0901.2529)
sums zero multiplicities at most \(m p^{d-1}\), proving the claim.
It also gives \(mD/p\) in place of \(m/p\) if entries of \(A_c\)
are polynomial of total degree at most D with \(A_0=0\).

For a full per-relative-type ledger, writing \(k=p^d\),
Jensen gives the quantitative obstruction
\[
 \sum_{c\ne0}\frac{|\mathrm{im}(I+A_c)|}{p^m}
 \ \ge\ (k-1)p^{-mk/(p(k-1))}.
\]
In particular at low binary relative-label rate
\(d\to\infty,\ d=o(m)\), the inverse-density exponent
\(1/2+o(1)\) of the expurgated diagonal selector is the
best possible over this whole family of linear matrix
pencils, not just coordinatewise maps. This does not
give the random-code exponent \(c_0\) as optimal, since
the low-weight expurgation actually improves it.

## 3. Punctured-flat bound even for nonlinear dependence on t

Here take **any** \(t\mapsto L_t\), with \(L_t:
\mathbb F_p^d\to\mathbb F_p^m\) linear only in c. Allow a
subset of good t of density \(g>1/p\). Define the union of
crossing types
\[
 U=\{t+L_t(c): t\text{ good},\ c\ne0\},\qquad
 \theta={p^{d-1}\over p^d-1}.
\]
The multiplicity method gives
\[
           |U|\ \ge\ 
       \left(\theta+\frac{1-\theta}{p g}\right)^{-m}.
\]
For a proof put \(\tau=(\theta+(1-\theta)/(pg))^{-1}\).
If \(|U|<\tau^m\), choose large integers H,D such that
\(|U|^{1/m}<D/H<\tau\) with fixed strict margins.
There is a nonzero polynomial \(P\) of total degree ≤D
vanishing to order ≥H on U, by counting monomials
\(\binom{D+m}{m}>|U|\binom{H+m-1}{m}\) as H grows with m
fixed. Choose an integer R with \(R>D/(pg)\) and
\(\theta D+(1-\theta)(R-1)<H\).
For each good t, and each Hasse derivative indexed α
with \(|\alpha|<R\), compose \(P^{(\alpha)}\) with
\(c\mapsto t+L_t(c)\). The resulting polynomial in c has
degree at most \(D-|\alpha|\) and multiplicity at least
\(H-|\alpha|\) at all \(c\ne0\). The sum of those
multiplicities exceeds \((D-|\alpha|)p^{d-1}\) by the
choice of R. So the composite is identically zero,
and in particular \(P^{(\alpha)}(t)=0\).
Now P has multiplicity ≥R on all good t, impossible since
\(g p^m R>Dp^{m-1}\). This also allows noninjective \(L_t\);
a matching implementation imposes its own injectivity.

For binary with many relative labels and a good fraction
tending to one, this gives full-bank coverage at least
\((4/3-o(1))^m\) distinct types. With uniform physical
differences a literal bank taking every crossed pair therefore
cannot gain more than exponent \(\log_2(3/2)+o(1)\) in its
type thinning. This is a union bound obstruction for punctured
affine flats, **not** a rank lower bound, nor a bound for tapes
that avoid some relative label pairs or use compressed crossing
corrections.
