# C898 digit shadows generalize to all rich positive-characteristic fields

Separate audit-derived extension. Fix a prime p, use a coefficient
field containing the finite subfields required below (in particular
the algebraic closure of F_p). The conclusions of C898's private
tape hold with the same width exponent \(\beta<1\), and its dense
\(N^2+O_\alpha(N^{2-\eta})\) leading count for every
\(\alpha<\frac13\log_2(4/3)\) carries to every such positive-
characteristic field. Coefficients need not be signed ternary.
This is not a descent to a fixed finite field or all rings, and
has no characteristic-zero claim. The older C893 any-ring result
remains stronger on coefficient/ring scope.

## 1. Base-p shadow bound

Let q=p^L, and choose a fixed block count R≥2 with β+1/R<1.
Put a=floor(L/R), Q=p^a and s=Q−1. Use lane exponents
\(0,s,\ldots,(w-1)s\). For \(w\le q^\beta\), the nonzero positive
differences e=js are <p^(a+βL) and strictly <Q^R−1 for large L.
Their base-p digitwise downsets thus jointly cost
\(p^{a+\beta L+O(1)}=q^{1-\Omega_\beta(1)}\). A negative exponent is
\(q-1-e\), digitwise complement of e to p−1, always in [1,q−2].

Write the original positive e in R blocks of a digits in base p.
Their sum in integers is \(j_0(Q−1)\) with \(1\le j_0<R\).
Indeed Q≡1 mod Q−1, sum is positive, and attaining R(Q−1) would
make every block maximal, impossible given e<Q^R−1. Its low a
digits represent Q−j0, the complement of j0−1 to all p−1 digits.
Thus every column of index at least ceil(log_p R) has output
digit p−1. During the addition, each carry is at most R−1:
if the incoming carry is at most R−1, the sum is at most
R(p−1)+(R−1)=Rp−1. If T consecutive high columns were all zero
in the R limbs, then their output digits would be the T lowest
digits of the incoming carry; requiring every one to be p−1
is impossible for T=ceil(log_p(R+1)). Therefore no such run ever
occurs. For the negative downsets this forbids the all-(p−1)
pattern in each of disjoint T-column windows of those R limbs.
Their union size is
\(q (1-p^{-RT})^{\lfloor(a-\lceil\log_p R\rceil)/T\rfloor}
=q^{1-\Omega_{p,R}(1)}\).
The high remaining L−Ra digits were not constrained in this
upper bound. Adding the exponent zero costs one.
The full shadow count d is \(O_{p,\beta}(q^{1-\delta})\) for
some fixed δ>0.

## 2. Interpolation and sign

Over data field containing F_q, use q evaluation gates t.
Let V span the monomials with exponents in the preceding shadow,
including 1. Choose d unisolvent helper points and let W be error
interpolation subtraction followed by restriction onto the other
q−d positions. For a target i, put factors \((t-i)^{a_\ell}\)
and \((t-i)^{-a_\ell}\) on lane ℓ when t≠i; both zero otherwise.
For distinct lanes p1,p2, the diagonal-coordinate coefficient
equals evaluation of \((t-i)^e\) for exponent \(e\in[1,q-2]\)
reduced modulo q−1. This includes t=i since e>0 and both factors
were set to zero there. By Frobenius expansion
\((t-i)^e=\prod_j(t^{p^j}-i^{p^j})^{e_j}\), its exponents lie in
the digit downset of e. Thus W kills it. For equal lanes the
coefficient vector is 1−δ_i, W sends it to −δ_i. Negate the output
routing in every characteristic; then all exact matching diagonal
coefficients are as desired. All errors are on offdiag row–column
pairs and paid by the whole literal w² monomial bank. Only
ordered separated products are used.

## 3. Fits arbitrary matching size k and binary outer code

The dense outer code C893 still uses its binary grid as *labels*,
so a coset may have size k a power of 2. Fix \(\beta<1\) and
\(w\le k^\beta\). Choose \(\beta<\theta<1\), and choose \(\beta_1<1\)
so \(\beta/\theta<\beta_1\). Expand k in base p. For every p-power
q_j≥k^θ in that expansion, with its multiplicity at most p−1,
use its q_j-gate original tape on q_j−d_j real slots. Each q_j
supports width w since \(w≤q_j^{\beta/\theta}\le q_j^{\beta_1}\).
The total helper deficit from these powers is
\(O(k^{1-\delta_1})\) by geometric summation (δ_1 from fixed
p,β_1). The small omitted powers contribute O(k^θ) original slots.
Take a final p-power q'≥2 times the sum of residual slots,
also ≥fixed threshold and \(w^{1/\beta_2}\) with \(\beta<\beta_2<1\).
Then \(q'=o(k)\), and its helper fraction is <1/2 for large q'
(or choose fixed threshold). Place all residual real pairs in
its nonhelper slots, padding other targeted entries with literal
zero inputs. The total private count is \(k+O_{p,\beta}(k^{1-\delta'})\)
for some δ'>0. Every real crossing in these separate tapes stays
in the same original coset's bank, and dummy factors vanish.
The data field contains finitely many indicated binary-or-pary
extensions; algebraic closure of F_p suffices. No scalar
restriction descent is part of the proof.

Insert this into the C893 code bank with rate \(\gamma\) near
\(c_0/3\), \(c_0=\log_2(4/3)\). The inequalities
\(\alpha<\tau<\beta\gamma\) and \(2\tau+\gamma<c_0\) can be met
for every \(\alpha<c_0/3\). Same outer tiling and positive slack
as C898 give all integer N and widths in the stated scope.
