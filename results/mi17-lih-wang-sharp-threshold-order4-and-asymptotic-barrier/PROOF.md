# MI-17 (Lih-Wang permanent inequality): status, sharp range at order 4, and failure of the inequality below t = 0.2659 in all large orders

Date of literature check: 2026-12-27 and 2026-12-28.

## 0. Status and scope

MI-17 asks, for all n >= 3, all doubly stochastic A of order n and all t in [1/2, 1], whether

    per(t J_n + (1-t) A) <= t per(J_n) + (1-t) per(A).        (LW)

**The frontier in the task brief is out of date.** Found during the literature check:

| Source | Claim | What was checked here |
|---|---|---|
| V. Hornung, github.com/muhuuh/lih-wang-permanent, commit cc48c83d (2026-12-27) | (LW) for n = 6..11 and all n >= 47, written proofs plus programs | README read; proofs not checked, programs not rerun |
| B. Dilouya, github.com/bdilouya/lih-wang-lean, commit 487a03d2 (2026-12-27) | (LW) for **every** order, Lean 4 | see below |
| C. Davis, github.com/1337isnot1337/solved-conjectures | (LW) for all sufficiently large n; every n >= 3 for t >= 31/32 | not checked |
| Q. Zhu and J. Wang, hexagon:2611.01331; W. Zhu, hexagon:2611.01376 | n = 5 | first paper read; certificates not rerun |

For the Dilouya repository: the final statement in Proof/ExactOfficial.lean is
exactly (LW) for all n >= 1. The repository's own inventory script matched all
3282 source modules to their recorded hashes. A text search of the sources found
no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern` or
macro/elaborator code. **The Lean build was not rerun here** (no Lean
toolchain, 8 GB RAM, under 8 GB free disk). So MI-17 has a public claimed
affirmative answer with formal evidence, and this file neither proves nor
independently confirms it. It is not peer reviewed as far as we found.

This file therefore does **not** claim a solution of MI-17. It answers the next
question: how far below 1/2 can t go? Let

    t*_n = inf { u : (LW) holds for all doubly stochastic A of order n, all t in [u,1] }.

MI-17 is the statement t*_n <= 1/2 for all n >= 3.

**Results proved here.**

* **Theorem 1 (sharp order 4).** t*_4 = 1/phi^2 = (3 - sqrt 5)/2 = 0.381966..., where
  phi is the golden ratio. At t = 1/phi^2 equality holds exactly for A = J_4 and
  for the matrices P(I + C)Q/2 with P, Q permutation matrices and C a 4-cycle.
* **Theorem 2 (every order).** For every n >= 3 there is a rational doubly
  stochastic A for which (LW) is violated for all t in (0, 1/9]. So t*_n > 1/9.
* **Theorem 3 (large orders).** Let G* = max over 0 < a < 1 of
  g(a) = ln(1-a) - a ln a + a, and C* = exp(-G*) = 0.73408... . For every
  eps > 0 and every n >= n_0(eps) there is a single rational doubly stochastic A
  of order n for which (LW) is violated for all t in (0, 1 - C* - eps]. So
  liminf t*_n >= 1 - C* > 0.265918.

With t*_3 = 1/2 (known) and MI-17, the numbers t*_n thus lie in (1/9, 1/2] and
their liminf in [0.2659, 0.5]. In particular t*_n does not tend to 0, although
the n-cycle, the numerically worst matrix for small n, suggests that it does.

We found no earlier statement of Theorems 1 to 3 (web search, plus a text
search of the three repositories above). That is a limited novelty check.

**Not proved here:** (LW) for any order n >= 5; the value of t*_n for n >= 5;
whether 1 - C* is the true limit.

**Notation.** s = 1 - t is the weight on A. J = J_n, X = A - J,
F(s) = per((1-s)J + sA), p_J = per J = n!/n^n. sigma_k(M) is the sum of the
permanents of all k by k submatrices, sigma_0 = 1. (LW) at s reads
F(s) <= (1-s) p_J + s per A. Expanding by the entries taken from the second matrix,

    per((1-s)J + sA) = sum_k sigma_k(A) s^k (1-s)^(n-k) (n-k)!/n^(n-k),     (1)
    per(J + sX)      = sum_k sigma_k(X) s^k (n-k)!/n^(n-k).                  (2)

verify.py does all computations below in exact rational arithmetic.

## 1. Theorem 1: reduction to one inequality

Let n = 4. X has zero row and column sums. Put r2 = sum x_ij^2 and

    a2 = r2/16,   a3 = (1/6) sum x_ij^3,   a4 = per X.

Then F(s) = 3/32 + a2 s^2 + a3 s^3 + a4 s^4. (The case s = 1 is checked as a
polynomial identity on the 10-dimensional cone of matrices with equal margins.
Each a_k is homogeneous of degree k in X, so the general case follows.) Hence

    [(1-s) p_J + s per A - F(s)] / (s(1-s)) = Q_A(s) := a2 + a3 (1+s) + a4 (1+s+s^2).   (3)

At s_0 = 1/phi we have 1 + s_0 = phi and 1 + s_0 + s_0^2 = 2. Define

    H(A) = Q_A(s_0) = a2 + phi a3 + 2 a4.

**Lemma 1.** a3 >= -r2/36.

Proof. For p in R^4, p >= 0, with sum S, and x_i = p_i - S/4,

    sum x_i^3 + (S/6) sum x_i^2 = (1/6) sum_{i<j<k} [ p_i(p_i-p_j)(p_i-p_k) + cyclic ] >= 0

by Schur's inequality (identity checked). Sum over the four rows with S = 1:
sum x_ij^3 >= -r2/6. QED

**Lemma 2.** If A != J and 0 <= y <= phi, then a2 + y a3 > 0.

Proof. By Lemma 1 it is at least r2 (1/16 - phi/36), and phi < 9/4. QED

**Lemma 3.** If H(A) >= 0 then Q_A(s) > 0 for 0 <= s < s_0, for every A != J.

Proof. If a4 > 0, then Q_A(s) > a2 + a3 (1+s) > 0 by Lemma 2, since 1 + s <= phi. If a4 <= 0, Q_A is
concave in s. Q_A(0) = per A - per J > 0 by the van der Waerden theorem with
its equality case (Egorychev, Falikman), and Q_A(s_0) >= 0. So Q_A > 0 on [0, s_0). QED

So it suffices to prove H >= 0 on the polytope Omega_4 of doubly stochastic matrices.

**Sharpness.** Let A_0 = (I + C)/2, C a 4-cycle. Then r2 = 1, a3 = 0,
a4 = 1/8 - 3/32 - 1/16 = -1/32, so Q_{A_0}(s) = (1 - s - s^2)/32. This is
negative for all s in (s_0, 1). Hence t*_4 >= 1 - s_0 = 1/phi^2.

## 2. Theorem 1: H >= 0 on Omega_4

**From the interior to the boundary.** Let A != J have all entries positive.
Write A = J + u(Y - J) with Y on the boundary and 0 < u < 1. With a_k taken at Y,

    H(A)/u^2 = h(u) := a2 + phi u a3 + 2 u^2 a4.

If a4 > 0 then h(u) > 0 by Lemma 2. If a4 <= 0, h is concave with h(0) = a2 > 0
and h(1) = H(Y), so H(Y) >= 0 implies h(u) > 0.

**Faces.** By Birkhoff's theorem the support E of a doubly stochastic matrix is
a union of permutations. Let P_E be the set of matrices in Omega_4 supported in
E. Its vertices are the permutation matrices supported in E, and any matrix on
its relative boundary has strictly smaller support. H is invariant under row
and column permutations and transposition.

We prove by induction on |E|, for E not the full set, that H >= 0 on P_E, and
that H > 0 at every point of P_E with support exactly E, except for the 4-cycle
matrix when P_E is the segment [I, C].

**The cycle face.** For A = (1/2+v) I + (1/2-v) C direct computation gives
a2 = 1/16 + v^2/2, a3 = v^2, a4 = -1/32 + 3v^2/2 + 2v^4 (polynomials of degree
at most 4, checked at nine values of v). So H = (7/2 + phi) v^2 + 4 v^4 >= 0,
with equality only at v = 0.

**All other proper faces.** Make H homogeneous of degree 4 on the span L_E of
P_E by using the common margin S: H = S^2 (sum x^2)/16 + phi S (sum x^3)/6 + 2 per(A - SJ).
Fix a point M of P_E with support E. For Y in L_E define c_0, ..., c_4 by

    H(T M + Y) = sum_k binom(4,k) T^(4-k) c_k(Y).

So c_k is homogeneous of degree k, c_0 = H(M) and c_4 = H. For Y in P_E,

    H((1-u)M + uY) = sum_k binom(4,k) (1-u)^(4-k) u^k c_k(Y).      (4)

Suppose

    c_0 > 0 and c_1, c_2, c_3 > 0 on P_E.                           (5)

A point of P_E with support E is M, where H = c_0 > 0, or it has the form
(1-u)M + uY with 0 < u < 1 and Y on the relative boundary. In the second case
H(Y) >= 0 by induction and (4) gives H > 0. This closes the induction once (5)
is proved.

**Certificates for (5).** verify.py enumerates all supports by starting with
the full one, deleting one cell at a time and passing to the union of the
remaining permutations. This reaches every support: if F is a proper subset of
E, delete a cell of E not in F; the reduced support still contains F. Up to
symmetry there are 33 classes: the full support, the cycle, and 31 others. For
each of the 31:

* M is an explicit positive rational combination of the vertices.
* z is a vector of entries of the matrix that forms a basis of the linear forms
  on L_E. All entries are written in z and checked on all vertices.
* c_0 > 0, and c_1, which is linear, is positive at every vertex.
* c_2 = z^T Q z + sum lambda_{ef} Y_e Y_f, with Q positive definite, lambda >= 0.
* c_3 = sum_{e in E} Y_e z^T Q_e z + sum lambda_{efg} Y_e Y_f Y_g, with all
  Q_e positive definite, lambda >= 0.

If P_E is one vertex only c_0 > 0 is needed. On P_E we have Y >= 0, Y != 0,
z != 0, so these identities give (5). They are exact: the program subtracts the
stored terms and puts the whole remaining polynomial into the matrices Q, using
z_a z_b z_c = Y_{e(a)} z_b z_c. It then tests positive definiteness of the
corrected matrices by exact elimination.

Each c_k is affine in phi. The certificates are checked at the rational numbers
1.618 < phi < 1.6181. Positivity at both ends gives positivity at phi. In total
710 positive definite matrices are checked.

**Conclusion.** H >= 0 on Omega_4, with equality only at J and at the 4-cycle
matrices. With Lemma 3 and the sharpness example, (LW) at order 4 holds for all
A exactly when s <= 1/phi or s = 1, that is t >= 1/phi^2 or t = 0. This proves
Theorem 1. QED

Theorem 1 contains MI-17 for n = 4 and extends it from [1/2, 1] to the sharp interval.

## 3. The one hole criterion

**Lemma 4.** Let A be doubly stochastic of order n, p = per A > 0, 0 < c < 1. If

    sigma_{n-1}(A)/(n p) > sum_{i=0}^{n-2} c^(-i) + (p_J/p) c^(-(n-1)),       (6)

then F(s) > (1-s) p_J + s p for every s in [c, 1).

Proof. The terms k = n and k = n-1 of (1) give F(s) >= s^n p + s^(n-1)(1-s) sigma_{n-1}/n.
So F(s) - s p - (1-s) p_J is at least (1-s) times

    s^(n-1) sigma_{n-1}/n - p (s + s^2 + ... + s^(n-1)) - p_J.

Divide by p s^(n-1): this is positive if and only if (6) holds with c replaced
by s. The right side of (6) decreases in c, so (6) at c implies it at every
s in [c, 1). QED

## 4. Theorem 2

**Chain matrices.** Let a_1 + ... + a_m = 1, a_i > 0, and q_1, ..., q_m >= 1. The
matrix Theta(a; q) has order N = 1 + sum q_i. It has one source row, one sink
column, and rows (i,k) and columns (i,k), 1 <= k <= q_i. Its nonzero entries are

    source -> (i,1): a_i;     (i,k) -> (i,k): 1 - a_i;
    (i,k) -> (i,k+1): a_i;    (i,q_i) -> sink: a_i.

It is doubly stochastic. A permutation in its support chooses one chain i, uses
all a_i entries of that chain and the diagonal entries of all other chains. So

    per Theta = sum_i a_i^(q_i+1) prod_{j != i} (1-a_j)^(q_j),
    sigma_{N-1}(Theta) >= prod_j (1-a_j)^(q_j)   (delete source and sink).

For m = 2, a = (1/2, 1/2) this is (I + C_N)/2 up to permutations.

**Orders 3 to 44.** Use: two equal weights for n <= 9; weights 9/25, 8/25, 8/25
with lengths 4, 3, 3 for n = 11; three weights 1/3 for the other n <= 20; four
weights 1/4 for n >= 21. Lengths are as equal as possible. For each n the
program builds the matrix, computes all sigma_k exactly, divides
F(s) - (1-s)p_J - s per A by s(1-s), and proves that the quotient is positive
on [8/9, 1] by Bernstein coefficients on subintervals.

**Orders n >= 45.** Write n = 4q + 1 + r, 0 <= r <= 3, q >= 11. Let
A = Theta(1/4,1/4,1/4,1/4; q,q,q,q) + I_r (direct sum). Then
p = per A = 4 (1/4)^(q+1) (3/4)^(3q) = (27/256)^q and sigma_{n-1}(A) >= (3/4)^(4q),
so sigma_{n-1}/p >= 3^q. By van der Waerden p_J <= p. With c = 8/9 the right
side of (6) is at most sum_{i=0}^{n-1} (9/8)^i < 9 (9/8)^(n-1). Since n <= 4q + 4,
(6) follows from

    3^q > 9 (4q+4) (9/8)^(4q+3).

This is true at q = 11. When q grows by 1 the left side is multiplied by 3 and
the right side by at most (9/8)^4 (13/12) < 3. This proves Theorem 2. QED

## 5. Theorem 3

**Layered matrices.** Let 1 <= f < m/2, a = f/m, q >= 1. L(m,f,q) has order
N = mq + f. It has f source rows, f sink columns, and q layers of m rows and m
columns. Its nonzero entries are

    source -> each column of layer 1:                      1/m
    row i of layer l -> column i of layer l:               1 - a
    row of layer l -> each column of layer l+1 (l < q):    a/m
    row of layer q -> each sink:                           1/m

It is doubly stochastic: f/m = a, m(a/m) = a, m/m = 1. Write (m)_g = m(m-1)...(m-g+1).

**Permanent.** The f sources must take f columns of layer 1. The other m-f
columns of layer 1 can only be reached by their diagonal entries. This leaves f
rows of layer 1, which must take f columns of layer 2, and so on. Hence

    p = (m)_f m^(-f) * kappa^(q-1) * (1-a)^(m-f) * f! m^(-f),
    kappa = (m)_f (a/m)^f (1-a)^(m-f).

**f holes.** The diagonal entries alone give sigma_{N-f} >= (1-a)^(mq).

**One hole.** Use f-1 of the sources and f-1 of the sinks in the same way. This
gives sigma_{N-1} >= const * kappa_1^q with

    kappa_1 = (m)_{f-1} (a/m)^(f-1) (1-a)^(m-f+1),
    kappa_1/kappa = (m-f) m / (f (m-f+1)) > 1,

since (m-f)/f > 1 and m/(m-f+1) >= 1. The constant depends only on m and f.

**Rate.** Put rho = (1-a)^m / kappa = ((m-f)/f)^f m^f/(m)_f and C(m,f) = rho^(-1/m).

**Proposition 5.** Fix m, f with f < m/2 and let c_0 > C(m,f), c_0 < 1. For all large
n there is a rational A of order n such that (LW) is violated for all s in [c_0, 1).

Proof. Take n = mq + f + r with 0 <= r < m and A = L(m,f,q) + I_r (direct sum).
The permanent is unchanged. The bounds for sigma_{N-1}, sigma_{N-f} hold for
sigma_{n-1}, sigma_{n-f}. Again p_J <= p.

(i) Choose c_1 in (c_0, 1) with c_1^(-m) < kappa_1/kappa. The left side of (6) is
at least const (kappa_1/kappa)^q / n. The right side at c = c_1 is at most
const c_1^(-mq). So (6) holds for large q, and (LW) fails on [c_1, 1).

(ii) Let s be in [c_0, c_1]. The term k = n-f of (1) gives

    F(s)/p >= f! n^(-f) (1-c_1)^f c_0^(n-f) (1-a)^(mq)/p >= const n^(-f) (c_0^m rho)^q.

Since c_0^m rho > 1, this tends to infinity uniformly in s. The chord is at most
max(p_J, p) = p. So (LW) fails on [c_0, c_1] for large q. There are only m
residues r, so the threshold is uniform. QED

**The limit.** With a = f/m,

    -ln C(m,f) = (1/m) ln rho = a ln((1-a)/a) - (1/m) sum_{i=0}^{f-1} ln(1 - i/m).

If m -> infinity and f/m -> a in (0, 1/2), the last sum is a Riemann sum for
the integral of ln(1-x) over [0, a], which is -(1-a) ln(1-a) - a. So

    -ln C(m,f) -> a ln((1-a)/a) + (1-a) ln(1-a) + a = ln(1-a) - a ln a + a = g(a).

We have g'(a) = -ln a - 1/(1-a) and g''(a) = -1/a - 1/(1-a)^2 < 0, so g is
strictly concave on (0,1) with a unique maximizer a*, given by
ln a* = -1/(1-a*). Exact bounds for logarithms give a* = 0.259246...,
G* = g(a*) = 0.309135... and 0.734081 < C* < 0.734082. Choosing f/m near a* and m large gives
C(m,f) < C* + eps, and Proposition 5 proves Theorem 3. QED

## 6. The cycle, and evidence that is not proof

**Exact cycle data.** For A = (I + C_n)/2, sigma_k = (2n/(2n-k)) binom(2n-k, k) / 2^k. For
3 <= n <= 12 a Sturm sequence shows that the quotient of F(s) - chord by s(1-s)
has exactly one zero s_n in (0,1), and (LW) fails for this A exactly on (s_n, 1).
Rounded up to six digits:

| n | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| s_n | 0.500000 | 0.618034 | 0.706134 | 0.772449 | 0.822163 | 0.859393 | 0.887398 | 0.908644 | 0.924939 | 0.937583 |

So t*_n >= 1 - s_n for these n. At n = 10, for example, three chains of length 3
violate (LW) already from about s = 0.8823 (floating point), below the cycle value.

**Numerical search (floating point, not reproduced by verify.py).**

* At s = 1/2, multistart descent over doubly stochastic matrices of orders 3 to
  10 found no violation. At n = 3 the minimum is 0, as known. For n = 4 to 10 the
  chord gap divided by per(J) ||A-J||^2 stayed above 0.02. At n = 9 and n = 10 only
  10 and 7 starts were used, so this is weak evidence there.
* At s <= 1/2, no violation in 3875 structured matrices of orders 6 to 60 (cycles,
  direct sums of blocks J_a and J_b, matrices x I + rest, layered matrices), nor
  among the circulants of orders 6 to 11 with 2 to 4 equal nonzero diagonals.
* For s > 1/2 and n = 4, ..., 7, at each tested s (0.6, 0.7, 0.8, 0.9, 0.97, 0.99) where
  a violation was found, the smallest gap divided by ||A-J||^2 agreed with the
  value of the cycle to 7 digits. For n = 8, bisection in s put the first
  violation between 0.8582 and 0.8602, at a cycle. (Where there is no violation
  the cycle need not be the minimizer, for example at n = 7, s = 0.6.) This is
  consistent with t*_n = 1 - s_n for n <= 8, proved here only for n = 4.

**Open questions.** (a) Is t*_n = 1 - s_n for 5 <= n <= 8? (b) Is lim t*_n = 1 - C*?
(c) Does t*_n < 1/2 - delta hold for all n >= 4 with a fixed delta > 0?

## 7. Published theorems used, and reproduction

Used without proof: Birkhoff's theorem; the van der Waerden theorem with its
equality case (Egorychev 1981, Falikman 1981). MI-17 itself, and the
repositories in section 0, are not used in any proof.

    python3 -IB verify.py      (exit code 0, a few seconds)
    python3 -IBO verify.py     (refuses, exit code 2)
    python3 -IBOO verify.py    (refuses, exit code 2)

verify.py uses only the standard library and exact integers and fractions. It
contains the order 4 certificates. They were found with a floating point
semidefinite solver, which has no role in the check. The program checks the
finite computations. The arguments around them (Lemmas 2 to 4, the induction
over faces, the permutation counts for general q, Proposition 5 and the limit)
are the written proofs above. It also compares the permanent formulas with
direct counts on small cases.
