# Inverse-fibre matching gives polynomial width at all ternary label degrees

**Theorem (analytic; audit requested).** For every sufficiently large
integer m let \(Q=3^m\) (no parity condition). For the nonvertical
affine-incidence mask \(y=ax+b\) and independent row and column
vectors, all \(Q^3\) requested ordered dot products of common width
\(1\le w\le Q^{1/10000}\) admit an exact signed-ternary circuit over
any associative unital data ring with \(Q^3+O(Q^{3-\eta})\) ordered
products for a fixed \(\eta>0\). No data division, field characteristic
assumption, interpolation on data, dense claim, or operation bound
including additions. The output flattening lower over fields is
\(Q^3\). This combines the inverse-fibre idea discovered in branch C
with the odd-label code and symmetric intercept price in branch B.
It strengthens the previous quadratic-extension-only construction on
exactly the same physical incidence mask.

## 1. Inputs to the inverse-fibre step

Use the section 4 prime-constant descent of
RIEMANN-ROCH-POLYNOMIAL-WIDTH-AFFINE-MASK.md, now with the single
label field \(K=F_Q=F_{3^m}\) as the residue field at the degree-m
place E. Explicitly, descend the second García–Stichtenoth tower
\(x_{i+1}^9+x_{i+1}=x_i^9/(x_i^8+1)\) to F3. The rational pole
of \(x_i\) stays simple and totally ramified at each step,
so the full constants are F3. Over F81 the 64 values of
\(x_1\) outside F9 with nonzero trace to F9 split completely at
each step (the right side is \(x_i^{10}/(x_i^9+x_i)\in F_9^*\)
and all nine trace preimages are nonzero-trace).
Each such point is in a Frobenius orbit of size four by its
\(x_1\)-value, producing at least \(16\cdot9^{j-1}\) places of
degree four at tower level j. The standard genus estimate
\(g_j\le9^j\) ensures enough degree-four places below.
One can avoid use of that exact estimate by choosing
\(n=\lfloor3g/4\rfloor\) instead: the point estimate
\(N_j(F_{81})\le82\cdot9^{j-1}\) and \(N_j/g_j\to8\)
then still give at least \(1.5g\) degree-four places eventually,
and the positive width exponent below continues to hold.

For each m take the largest stage with \(g\le m/64\); the asymptotic
ratio bound \(g_{j+1}\le10g_j\) gives \(g>m/640\). For completeness
this bound follows even without a genus formula from the degree-nine
extensions and \(N_{j+1}(F_{81})\le9N_j(F_{81})\), since both
\(N_j/g_j\to8\). The place E of degree m exists by Hasse–Weil:
\[
 mB_m \ge 3^m+1-2g3^{m/2}
          -\sum_{d\mid m,\ d<m}(3^d+1+2g3^{d/2})>0 .
\]
The right error is \(O(m(g+1)3^{m/2})\). Take
\(n=\lfloor4g/5\rfloor\), choose \(2n\) distinct degree-four places
\(P_{i,\eta}\) for \(\eta\in\{1,-1\}\subset F_3\) and the additional
rational pole \(P_\infty\). The fallback n above also works
in all estimates (and preserves exponent 1/10000). Set
\(B=(8n+2g-1)P_\infty,\ A=(m-1)P_\infty-B\).
Evaluation at E injects \(L(A+B)\); evaluations at the chosen
places are jointly surjective on each of \(L(A),L(B)\) by the
degree-\(8n\) subtraction and Riemann–Roch. Extend the simultaneous
map at these places from \(\operatorname{ev}_E L(A+B)\) to a
surjective F3-linear map
\(\pi:K\twoheadrightarrow U=(F_{81})^{2n}\), fixing residue
identifications once. Only on products in the Riemann–Roch space
will multiplicativity be used.

Choose a ternary linear code of length n, minimum distance
\(j_0=\lceil n/3\rceil\) and even dimension d the largest even
integer \(\le n/5\), greedy by Gilbert–Varshamov:
\(H_3(1/3)=1-\tfrac13\log_3 2<4/5\). Use one F3-linear section
of evaluation on \(L(B)\) to lift each symbol \(c_i\) identically
to both roles \(P_{i,\eta}\). This gives a subspace \(V\subset K\)
of size \(k=3^d\), by injection at E. Its symbols \(\pm1\) remain
in the fixed F3 subfield inside each residue field.

## 2. Simultaneous inverse-fibre intersection

For a desired type \(t\in U\) let \(L_t\) be the affine F3-subspace
of \(K\) of elements \(u\in\operatorname{ev}_E L(A)\) with
\(\pi_{i,\eta}(u)=-t_{i,\eta}/\eta\) for all roles. The prescription
is feasible since evaluation on \(L(A)\) is surjective. Let
\(b=\deg B\). Its exact codimension is
\[
 c=b+g+8n=16n+3g-1\le15.8g-1 .
\]
Indeed \(\dim L(A)=m-b-g\), and the fixed role values cost
\(2n\cdot4=8n\) more F3 dimensions. Since \(g\le m/64\),
\(m/4-c\) has linear slack (\(\ge m/320+1\)).

By additive orthogonality the number of \(s\ne0\) with
\(s,s^{-1}\in L_t\) is at least
\[
                            (Q-1)3^{-2c}-2\sqrt Q>0 .
\]
Here is the complete summation: each indicator of \(L_t\) has
a \(3^{-c}\) normalized sum over its annihilator under the
nondegenerate field trace pairing. Multiplying the two indicators
and summing over \(s\in K^*\), the zero-zero term is \(Q-1\).
Every other term is an additive Kloosterman sum
\(\sum_{s\in K^*}\psi(a s + b' s^{-1})\) times a unit character
phase. With both coefficients nonzero Weil bounds its absolute
value by \(2\sqrt Q\); with exactly one nonzero it is −1.
After the \(3^{-2c}\) normalization the entire absolute error
is bounded by \(2\sqrt Q\), not that bound tracking the fibre
cardinality. This proves positive intersection for every t.
Directions are label-only, chosen e.g. by deterministic enumeration.

Now for \(\lambda\in V\) with codeword c_\lambda, evaluations give
\[
 \pi_{i,\eta}(s\lambda)=\pi_{i,\eta}(s^{-1}\lambda)
                       =-(c_{\lambda,i}/\eta)\,t_{i,\eta}.
\]
Both products actually arise from \(L(A)L(B)\subset L(A+B)\)
at E, so independent extensions of pi outside the evaluated
space never affect this identity. In particular
\(\pi(s\lambda)=\pi(s^{-1}\lambda)\). If \(\lambda\ne0\), at least
\(j_0\) groups have \(c_{\lambda,i}=\eta\ne0\), and the corresponding
role of \(t+\pi(s^{-1}\lambda)\) is zero.

Let \(\mathcal S\subset U\) be the types with at least \(j_0\)
groups having a zero in one of their two roles. All uniform type
coordinates are independent F81 scalars, hence
\[
 {|\mathcal S|\over |U|}
 \le {n\choose j_0}2^{j_0}81^{-j_0}
 \le 2^n(2/81)^{n/3}
 =3^{-\rho n},\qquad \rho=(4/3)(1-\log_3 2)>0.49.
\]
Only a **single** F81 scalar per role is used, not two as in the
norm-one argument. The larger relative distance \(1/3\) and lower
code rate \(1/5\) compensate in the bank estimate.

## 3. Geometry, exact partition and physical bank

The type of a slope and abscissa is now
\(T(a,x)=\pi(x)-\pi(a)\in U\). It is not \(x-f(a)\), and a type
does not determine x for fixed a. Its fibre is stable under
the additive subspace
\[
                 \{(s\lambda,s^{-1}\lambda):\lambda\in V\},
\]
because the two projections agree by §2. Partition the entire
fibre into cosets of this subspace. Each is a matching of
k distinct slopes and k distinct abscissae, since \(s\ne0\).
For a coset write \(a_i=a_0+s v_i,\ x_i=x_0+s^{-1}v_i\),
\(c_*=s^{-2},\nu=x_0-c_*a_0\), so \(x_i=c_*a_i+\nu\).
For every intercept parameter \(\beta_0\in K\) use
\(b_i=\beta_0-\nu a_i-c_*a_i^2/2\) and \(y_i=a_i x_i+b_i\).
This only divides label coefficients by two in F3.
Every slope–abscissa pair is in one type and coset; varying
\(\beta_0\) runs through every intercept for that pair once.
Hence the matchings partition exactly the \(Q^3\) requested
physical outputs.

For two distinct positions on this same coset, write
\(\lambda=v_j-v_i\in V\setminus\{0\}\).
The cross type is
\(T(a_i,x_j)=t+\pi(s^{-1}\lambda)\in\mathcal S\).
Its incidence offset \(y_j-a_i x_j-b_i=c_*(a_j-a_i)^2/2
=\lambda^2/2\) belongs to one fixed nonzero set
\(D\) of size \((k-1)/2\), independent of t, s, coset or
\(\beta_0\). There are exactly \(Q^3/|U|\) ordered physical
row–point pairs per fixed type and offset: choose a,b freely,
choose x among the \(Q/|U|\) preimages of its specified
\(\pi(x)\), then y is fixed by the offset. This replaces the
\(Q^2\) figure for a bijective original type; overbilling it by
\(Q^2\) here would be wrong.

Use C892's signed matching tape with \(k+(w-1)\sqrt{k}\)
private products and the bank of at most \(w^2\) literal lane
monomials per physical cross pair. The model and signs are
identical to section 3 of the quadratic-extension theorem.
It yields
\[
 R/Q^3\le 1+(w-1)/\sqrt{k} + w^2 |D||\mathcal S|/|U| .
\]
For \(n=\lfloor4g/5\rfloor>m/800-1\), one has
\(d/2\ge n/10-1>m/8000-O(1)\). Even using the fallback n,
\(d/2>3m/25600-O(1)>m/10000+cm\) with c>0. Thus
\(w\le Q^{1/10000}\) is eventually below \(\sqrt{k}\)
and private overhead decays. The bank ratio is at most
\(3^{(.4-\rho)n}\), again a fixed negative power of Q. This
proves the stated uniform result for all large m with
deterministic finite search for auxiliaries. The explicit
construction is not a claim of low generation time. Nor is the
result affected by the denser rectangle upper bound of
[Uznański](https://github.com/izulin/thinmatmul): the outputs
here are the stipulated physical incidences, not dense hulls.

## Finite odd-degree replay

PYTHONDONTWRITEBYTECODE=1 python3 replay_rr_inverse_fiber_ternary.py
checks a genus-zero fixture with actual label field \(F_{3^{13}}\).
It finds five **nonconstant s with literal inverses** inside the same
distinguished polynomial interpolation space; all five pairwise
role projections agree and give five different actual types.
A three-position, two-lane signed tape then verifies 480 physical
cross-offsets/types and 240 ordered \(M_2(\mathbb Z)\) outputs, not
just commutative scalars. This is a finite projected-fibre and routing
check with low-deg roles; it does not replace the paragraph using
Weil for all fibres or the positive-genus asymptotic construction.
