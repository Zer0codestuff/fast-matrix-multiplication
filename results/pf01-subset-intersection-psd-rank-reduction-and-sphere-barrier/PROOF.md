# PF-01: a constant-factor improvement of the PSD-rank lower bound for subset-intersection matrices

Status: PARTIAL. The exact value of rank_psd(M^(n)) is NOT determined here for
any n >= 7. In particular n = 7, 8, 9 stay open. What is proved is a new lower
bound, first effective at n = 44 and improving the leading asymptotic constant,
and an exact statement explaining why the known upper construction cannot be
improved inside its own class.

## 0. Results

Notation: r = floor(n/2), T(k) = k(k+1)/2 = dim S^k, where S^k is the space of
real symmetric k x k matrices, <A,B> = tr(AB), and [n] = {1,...,n}. For an
integer c >= 0 let m(c) be the largest integer m with m(m-1)/2 <= c. Put

    N(M,n) = coefficient of z^M in (1-z)^(M+1) / (1-2z)^(n+1).

**Theorem A (obstruction).** Suppose n >= 5 and M^(n) has a real PSD
factorization of size k. Then T(k) >= n, and with

    c = floor((T(k)-n)/2),   m = m(c),   M = k m - m(m-1)/2

one has C(n, r) <= N(M,n).

**Theorem B (all-n consequences).** Let k = rank_psd(M^(n)).

1. If k >= 9 then T(k) >= n+2. For example rank_psd(M^(44)) >= 10,
   rank_psd(M^(54)) >= 11, rank_psd(M^(65)) >= 12.
2. For every n >= 631, T(k) >= (51/50) n.
3. liminf over n of T(k)/n is at least 41/40, that is
   rank_psd(M^(n)) >= (sqrt(2.05) - o(1)) sqrt(n), and sqrt(2.05) = 1.4317...

The previous general bounds were T(k) >= n (ordinary rank) and T(k) >= n+1
(Holden's draft), both asymptotic to sqrt(2) sqrt(n) = 1.4142... sqrt(n). Item 3
improves the leading constant. The known upper bound is ceil(2 sqrt(n-2)), so a
gap between 1.4317 and 2 remains.

**Theorem C (sphere barrier).** Let d >= 1. The least k for which there are maps
A, B from the unit sphere S^d in R^(d+1) to the PSD cone of S^k with
tr(A(x)B(y)) = 1 - <x,y> for all x, y in S^d is exactly ceil(2 sqrt(d)).

The rows of M^(n), after complementing columns, are points of a sphere of
dimension n-2 and the entries are the sphere slacks. So ceil(2 sqrt(n-2)) is
optimal among all factorizations that extend to the whole sphere, and any better
factorization of M^(n) must use the finiteness of the point set.

## 1. Literature check (28 December 2026)

The canonical entry (OpenProblemsInNLA PF-01, last checked there 2026-09-13) lists
rank_psd = 4 for n = 5, 6 and the bound ceil(2 sqrt(2 floor((n-1)/2)))
(Colbrook), and partial conditions at n = 8, 9 (Holden). Two points in the
archived Holden material sharpen the usual summary and are not claimed here:

* the upper bound ceil(2 sqrt(n-2)), by stereographic projection;
* the exclusion of equality T(k) = n for k >= 3, that is T(k) >= n+1.

Both appear there as proof drafts outside the scope of the repository's
independent review. The upper bound is reverified exactly by verify.py for
5 <= n <= 9 and is only used for comparison. The second item is not used in any
proof below. Web and repository searches found no determination of any n >= 7.
Absence from a search is not proof of absence.

## 2. Setup

Complementing the column index J = [n] \ K turns M^(n) into the symmetric matrix

    D_{IK} = r - |I cap K| = |I \ K|,   |I| = |K| = r.

Column permutations preserve PSD rank. Let E be the matrix with rows 1_I^T. It has
rank n, and

    D_{IK} = sum_{i in I} (1_{K^c})_i,   so column K of D is E 1_{K^c}.   (1)

Also D = E H E^T with H = (1/r) 11^T - Id invertible, so rank D = n and the column
space of D equals im E.

Let D_{IK} = tr(A_I B_K) with A_I, B_K PSD of size k. Let a, b be the dimensions of
span{A_I}, span{B_K}. Writing D = U V^T in orthonormal coordinates of S^k, with
rank U = a and rank V = b, Sylvester's inequality gives

    a, b >= n   and   a + b <= T(k) + n.

Since D is symmetric the two families can be exchanged, so assume a <= b. Then

    T(k) >= n,   c_1 := a - n <= c = floor((T(k)-n)/2).                    (2)

Consider the linear map alpha: S^k -> R^{rows}, alpha(Y) = (tr(A_I Y))_I. Its image
has dimension a and contains im E, because alpha(B_K) is column K of D and those
columns span im E. Hence V0 := alpha^{-1}(im E) has codimension a - n = c_1. Write
V0 as the orthogonal complement of a subspace Nn of S^k with dim Nn = c_1. As E is
injective there is a unique linear beta: V0 -> R^n with

    tr(A_I Y) = sum_{i in I} beta_i(Y)   for all I and all Y in V0.        (3)

By (1), B_K lies in V0 and beta(B_K) = 1_{K^c}. Choose X_1,...,X_n in S^k with
beta_i(Y) = <X_i, Y> on V0.

## 3. Rank reduction that keeps strict separation

**Lemma 1.** Let Nn be a subspace of S^k of dimension c, let B be PSD with
B orthogonal to Nn, and let P_1,...,P_N (N >= 1) be PSD with <P_l, B> > 0 for all l.
Then there is a PSD matrix B' orthogonal to Nn, with range B' contained in range B,
with <P_l, B'> > 0 for all l, and with rank mu satisfying mu(mu-1)/2 <= c.

*Proof.* Among all PSD B' that are orthogonal to Nn, have range inside range B and
satisfy <P_l,B'> > 0 for all l (B is one), take one of minimal rank mu >= 1. Let
R = range B', let L be the space of symmetric forms supported on R and orthogonal to
Nn, and let S = {Y in L : Y PSD}. Then d := dim L >= mu(mu+1)/2 - c, S is a closed
pointed convex cone, and B' is interior to S in L because it is positive definite
on R.

Suppose mu(mu-1)/2 > c. Then d > mu, so d >= 2. Let Y be in the boundary of S
relative to L. If Y is not 0, it is singular on R, so rank Y < mu, and by
minimality <P_l, Y> = 0 for some l. This also holds for Y = 0. We claim

    S = {Y in L : <P_l,Y> >= 0 for all l}.

The inclusion of S in the right side is clear. If Y is in the right side but not in
S, the segment from B' to Y leaves S at a boundary point (1-t)B' + tY with
0 <= t < 1, where every functional is at least (1-t)<P_l,B'> > 0, a contradiction.

So S is a pointed polyhedral cone of dimension d and has a chain of faces
F_0 = {0}, F_1, ..., F_d = S, each strictly inside the next. For a face F let R_F
be the sum of the ranges of its members; a relative interior point Y_F is positive
definite on R_F. If F' is a face strictly inside F, then R_{F'} is strictly inside
R_F: if they were equal then Y_{F'} - eps Y_F would be PSD and in L for small
eps > 0, so Y_{F'} = eps Y_F + (Y_{F'} - eps Y_F) with both terms in S. The face
property would put Y_F in F', and then F would be contained in F'. Therefore
the d+1 dimensions dim R_{F_j} strictly increase from 0 to at most mu, so d <= mu.
This contradicts d > mu. QED

**Lemma 2.** Under the assumptions of Section 2, for every r-subset K there is a PSD
matrix B'_K in V0 of rank at most m(c_1) with

    max_{i in K} beta_i(B'_K) < 1 < min_{j not in K} beta_j(B'_K).

*Proof.* Apply Lemma 1 to B = B_K, the space Nn of dimension c_1, and the matrices
P_{ij} = A_{(K \ {i}) cup {j}}, i in K, j not in K. The hypothesis holds because
tr(P_{ij} B_K) = D_{(K-i+j),K} = 1. We obtain B' with rank mu, mu <= m(c_1). Since
tr(A_K B_K) = 0 and both are PSD, A_K B_K = 0, and range B' inside range B_K gives
tr(A_K B') = 0. By (3),

    sum_{i in K} beta_i(B') = 0,
    0 < tr(P_{ij} B') = tr(A_K B') + beta_j(B') - beta_i(B') = beta_j(B') - beta_i(B').

Thus max_K beta < min_{K^c} beta, and max_K beta >= 0 because the sum over K is 0.
There is a number t > 0 strictly between them. Replace B' by B'/t. QED

## 4. Passage to quadratic forms

Let m = m(c) with c from (2), so m >= m(c_1). Also m <= k: otherwise
k(k+1)/2 <= c <= T(k)/2, which is false. Write B'_K = L L^T with L of size k x m
(pad with zero columns). By an LQ factorization, replacing L by L O with O orthogonal,
we may take L_{pq} = 0 for q > p. Such L form a real vector space of dimension
M = km - m(m-1)/2. Define n real quadratic forms in the M+1 variables (L, w):

    q_i(L,w) = <X_i, L L^T> - w^2,   i = 1,...,n.

By Lemma 2, for every r-subset K there is a point xi_K (with w = 1) at which q_i < 0
for i in K and q_i > 0 for i not in K. Hence

    n real quadratic forms on R^(M+1) attain at least C(n,r) distinct
    sign vectors in {-1,+1}^n.                                            (4)

## 5. Counting sign vectors

**Lemma 3.** For M, n >= 1, n real quadratic forms on R^(M+1) attain at most N(M,n)
sign vectors in {-1,+1}^n.

*Proof.* Pick one point for each attained vector. The finitely many strict
inequalities at these points survive a small perturbation of the coefficients. So we
may assume that q_1,...,q_n, together with a positive definite q_0 close to
the sum of squares, are generic: the quadrics Q_i = {q_i = 0} in complex projective
space P^M, i = 0,...,n, are smooth and their union Z has simple normal crossings
(Bertini).

Quadratic forms have well defined signs on RP^M. Points with distinct sign vectors
lie in distinct connected components of RP^M minus the union of Q_1,...,Q_n. In such
a component Om consider

    F = |q_1 q_2 ... q_n| / q_0^n,

a well defined continuous function on RP^M (q_0 has no real zero), positive on Om and
zero on its boundary. F has a maximum over the closure of Om, attained in the
open set Om. There

    eta = sum_{i=1}^n dq_i/q_i - n dq_0/q_0

vanishes. Distinct components give distinct zeros.

It remains to bound the zeros of eta. The form eta is a global section of the rank M
bundle W = Omega^1_{P^M}(log Z): the residues 1,...,1,-n weighted by the degree 2 sum
to zero. At a point of Z the section eta is not zero, since its residue along each
component through that point is not zero. So its zero set in P^M is a closed
projective variety contained in the affine variety P^M minus Z, hence finite. The
zero scheme of a section of a rank M bundle on a smooth M-dimensional projective
variety, when finite, has length equal to the top Chern number c_M(W). The residue
sequence

    0 -> Omega^1 -> W -> direct sum over i of O_{Q_i} -> 0,

together with c(O_{Q_i}) = 1/(1-2h) and c(Omega^1) = (1-h)^(M+1), gives

    c(W) = (1-h)^(M+1) / (1-2h)^(n+1),

so c_M(W) = N(M,n). QED

(The count is the standard maximum likelihood degree formula of Catanese, Hosten,
Khetan and Sturmfels, Amer. J. Math. 128 (2006). For M = 1 it equals 2n, which is
sharp as a count of components: 2n points cut a circle into 2n arcs.)

**Proof of Theorem A.** Combine (2), (4) and Lemma 3. QED

## 6. Proof of Theorem B

*Monotonicity.* M^(n-1) is a submatrix of M^(n) (add the new element to all row sets
if n is even, to all column sets if n is odd). So if size k is impossible at n, it is
impossible at every n' >= n.

*Item 1.* First let 9 <= k <= 35 and n = T(k) - 1. Here c = 0, m = 1, M = k.
verify.py checks C(n, r) > N(k,n) in exact integers, so size k is impossible for
every n >= T(k) - 1, that is T(k) >= n+2 when size k is possible. For k >= 36,
item 2 below gives T(k) >= (51/50)n for n >= 631, so T(k) - n >= 2, while for
n <= 630 one has T(k) >= T(36) = 666 >= n+2.
The examples are k = 9, 10, 11. Their next bound follows from monotonicity in k: a
factorization of smaller size can be padded with zeros.

*Item 2.* Suppose n >= 631 and size k is possible with T(k) < (51/50) n. As
T(k) >= n > 630 = T(35), k >= 36.

Finite range. If n < 4900 then T(k) < 4998, so k <= 99. For all 36 <= k <= 131 set
n_1 = floor(50 T(k)/51) + 1, the least integer with T(k) < (51/50) n_1. verify.py
checks C(n_1, floor(n_1/2)) > N(M,n_1) with the parameters of Theorem A. Hence size k
is impossible at n_1 and, by monotonicity, at n >= n_1.

Tail. Let n >= 4900. Then c <= n/100. From m(m-1)/2 <= c we get
(m-1)^2 <= 2c, so m <= m* := 1 + sqrt(n/50). Also k < sqrt(2T(k)) < sqrt(2.04 n) and
k >= sqrt(2n) - 1 >= m*. The function x -> kx - x(x-1)/2 increases for x <= k, so

    M <= k m* - m*(m*-1)/2 <= (sqrt(0.0408) - 0.01) n + sqrt(2.04 n)
      < 0.192 n + 1.43 sqrt(n).

In particular M <= n. Then

    (1-z)^(M+1)/(1-2z)^(n+1) = ((1-z)/(1-2z))^(M+1) (1-2z)^(-(n-M))

has nonnegative coefficients, so for every z in (0,1/2)

    N(M,n) <= z^(-M) (1-z)^(M+1) (1-2z)^(-(n+1)).                         (5)

With z = 1/11 this gives N(M,n) < 10^M (11/9)^(n+1). Since C(n,r) >= 2^n/(n+1),
Theorem A yields, using log2(10) < 3.322 and log2(11/9) < 0.2896,

    n <= 3.322 (0.192 n + 1.43 sqrt(n)) + 0.2896 (n+1) + log2(n+1),

hence 0.0725 n - 4.751 sqrt(n) <= log2(n+1) + 0.2896. At n = 4900 the left side is
22.68 and the right side is below 12.56. The difference of the two sides is
increasing for n >= 4900 (derivative in sqrt(n)). Contradiction.

*Item 3.* Suppose T(k) <= (41/40) n for infinitely many n, with k = rank_psd(M^(n)).
The same computation with c <= n/80 gives

    M/n <= sqrt(2 (41/40)(1/40)) - 1/80 + o(1) = sqrt(0.05125) - 0.0125 + o(1),

which is below 0.21389 for large n. Use (5) with z = 2/21, where (1-z)/z = 19/2 and
1/(1-2z) = 21/17. Theorem A gives

    1 <= 0.21389 log2(19/2) + log2(21/17) + o(1).

But 0.21389 log2(19/2) + log2(21/17) < 1; verify.py checks the equivalent integer
inequality 19^21389 21^100000 < 2^121389 17^100000. Contradiction. So
T(k) > (41/40) n for all large n, and k ~ sqrt(2T(k)) gives the stated bound. QED

Remark. Optimizing z moves the constant 1/40 only in the fourth decimal place, so
41/40 is essentially what this counting argument gives. The method says nothing for
4 <= k <= 8: there c = 0 at n = T(k)-1 and the count in Lemma 3 exceeds C(n,r).
In particular it does not decide n = 7, 8, 9.

## 7. Proof of Theorem C

*Upper bound.* Let ab >= d, a + b = k. Fix a pole p in S^d. For x = t p + u with u
orthogonal to p and x not p, let Y be the image of u under an isometric embedding of
R^d into R^(a x b), lam = 1 - t > 0, Z = Y/lam, and

    A(x) = lam [Z; Id] [Z^T, Id],   B(x) = (lam/2) [Id; -Z^T] [Id, -Z].

Then tr(A(x)B(y)) = (lam_x lam_y/2) |Z_x - Z_y|^2 = 1 - <x,y>. For x = p use
A(p) = diag((2/a) Id_a, 0) and B(p) = diag(0, (1/b) Id_b). Then
tr(A(p)B(y)) = (2/a)(lam_y/2) a = lam_y = 1 - <p,y>, tr(A(x)B(p)) = lam_x = 1 - <x,p>,
and tr(A(p)B(p)) = 0. The least a + b
with ab >= d is ceil(2 sqrt(d)).

*Lower bound.* Let A, B be given (no continuity is assumed). Choose y_1,...,y_s such
that the B(y_j) span span{B(y)}. The set

    G = {(x,Y) : x in S^d, Y PSD, tr(Y B(y_j)) = 1 - <x,y_j> for j = 1,...,s}

is semialgebraic and projects onto S^d, so it has a semialgebraic selection
x -> A~(x). For each y, B(y) is a combination of the B(y_j), so
tr(A~(x)B(y)) = tr(A(x)B(y)) = 1 - <x,y> for all y. If range A~(x) = range A~(x'),
then A~(x')B(x') = 0 (PSD with zero trace product) implies A~(x)B(x') = 0, so
<x,x'> = 1 and x = x'. Hence x -> range A~(x) is an injective semialgebraic map from
S^d to the disjoint union of the Grassmannians Gr(p,k), whose dimensions are p(k-p).
Injective semialgebraic maps do not lower dimension, so d <= floor(k^2/4), that is
k >= ceil(2 sqrt(d)). QED

*Link with M^(n).* With w_I = 1_I - (r/n) 1 and R^2 = r(n-r)/n one has |w_I| = R and
D_{IK} = R^2 - <w_I,w_K>, so D is a finite submatrix, times R^2, of the slack of the
sphere S^(n-2). No priority is claimed for Theorem C; it may be known in the
literature on semidefinite lifts of the ball.

## 8. Numerical evidence (not used in any proof)

Levenberg-Marquardt on A_I = U_I U_I^T, B_K = V_K V_K^T, objective
(sum over I != K of (tr(A_I B_K) - D_IK)^2 + sum over I of |U_I^T V_I|_F^2) / |D|_F^2,
random starts, floating point. "Best" is the smallest value reached.

| n | size | column counts of (U,V) | runs | best |
|---|------|------------------------|------|------|
| 7 | 4 | (2,2) | 148 | 1.54e-3 |
| 7 | 4 | (3,3), no loss of generality | 17 | 1.26e-3 |
| 7 | 4 | (3,2) | 20 | 1.27e-3 |
| 7 | 4 | (3,1) | 67 | 1.13e-2 |
| 8 | 4 | (2,2) | 15 | 8.16e-3 |
| 8 | 4 | (3,3) | 2 | 4.42e-3 |
| 9 | 5 | (2,3), (3,2) | 6, some stopped by a time limit | 1.99e-3 |

Positive controls: the same code reaches 1e-28 at (n,size) = (6,4) and 1e-18 at (7,5).
The floors suggest, but do not prove, rank_psd(M^(7)) = rank_psd(M^(8)) = 5. The six
runs at (9,5) are too few to suggest anything firm.

At n = 6 the converged size-4 solutions with ranks (2,2) all had factor spans of
dimension (8,8) and, modulo congruence, a solution space of local dimension 8. This
matches the family obtained from Theorem C by moving the sphere S^4 with its
15-dimensional conformal group modulo the 7-dimensional part realized by congruence.
A second type, ranks (1,3) with spans (10,6), was also found. A proof that these are
the only size-4 factorizations at n = 6 would be a natural route to n = 7: if all
seven sub-factorizations on 6-subsets are of the first type, any two column triples
in [7] share a missed element, so all the factors have a common graph normal form,
and that form has rank at most ab + 2 = 6 < 7. This classification is NOT proved
here, and the second type would also have to be handled.

## 9. What remains open

* rank_psd(M^(n)) is in {4,5} for n = 7, 8. For n = 9 the interval is [4,6].
* The asymptotic constant lies between sqrt(2.05) and 2.
* No improvement of the upper bound ceil(2 sqrt(n-2)) was found. Theorem C explains
  only why sphere-extendable constructions cannot give one.
* The proofs here have not been externally reviewed. verify.py checks the finite and
  algebraic parts; Lemmas 1 to 3 and Theorem C rest on the written arguments.

## 10. Verification

    python3 -IB verify.py      (about 8 seconds, deterministic output)
    python3 -IBO verify.py     (refuses, exit code 2)
    python3 -IBOO verify.py    (refuses, exit code 2)

The verifier recomputes (1) and the ranks for 5 <= n <= 9, all trace products of the
known upper construction for 5 <= n <= 9 in exact arithmetic over Q(rho) with
rho^2 = 2r(n-r)/n, two formulas for N(M,n), every finite inequality used in Theorem B,
and the rational inequalities in the two tail estimates.
It also prints a table of the improved lower bounds.
