# Marcus's block-permanent inequality for 2 x 2 blocks: up to six block rows, and all sizes in rank two

Target: OpenProblemsInNLA **MI-12**. Companion script: `verify.py` (pure Python 3 standard library, exact arithmetic, certificates embedded).

## 0. Statement, status, results

Let `m, k >= 2`, let `A` be a complex Hermitian positive semidefinite (PSD) matrix of order `mk`, cut into `m x m` blocks `A_ij` of size `k x k`, and let `G = (per A_ij)`. MI-12 asks whether

    per(A) >= per(G)                                                        (MI-12)

always holds. Write **MI(m,k)** for the assertion that it holds for all such `A` with these parameters.

**What was known (checked 27 December 2026).**

* Lieb 1966: MI(2,k) for all k.
* Tubbenhauer, arXiv:2611.22058v1, Theorem 1A.1: MI(m,k) for `m <= 4` and all k; for `m = 5`, `k >= 3`; and whenever `2^k - 1 >= m(m-1)(2m-1)/(6 floor(m/2))`. An example in the paper's section on disjoint packet pairs also checks its matrix criterion at (6,4). The paper states that "the general five-block quadratic case" is unresolved by its methods and exhibits an obstruction to its marked-packet transfer there.
* Pate 1982 proved an asymptotic result for **real** A. The secondary sources describe its range differently: Wanless (after Conjecture 3) says that MI-12 holds for real A when m is large relative to k, while Tubbenhauer says that it holds for fixed m and all sufficiently large k, with the stronger right side `per((|G_ij|))`. We have not consulted the original, and we make no use of it.
* The MI-12 README (last checked 2026-11-29) lists (5,2), and the small k with `m >= 6` outside that bound, as open. We found no later resolution in a bounded search.

**Results proved here.**

* **Theorem 1.** MI(5,2) and MI(6,2) hold: for every complex Hermitian PSD matrix of order 10 or 12 cut into 2 x 2 blocks, `per(A) >= per(G)`. The proof is an exact rational sum-of-squares certificate. (5,2) was the smallest open case.
* **Corollary 2.** With Tubbenhauer's theorem, MI(m,k) holds for all `m <= 5` and all k. For `m = 6` it holds for every k except possibly `k = 3` (using also Tubbenhauer's example at (6,4)).
* **Theorem 3.** Let `rank A <= r`, and `H_{r-1} = 1 + 1/2 + ... + 1/(r-1)`. Then `per(A) >= per(G)` whenever

      (r+mk-1)!/(r-1)!  >=  m! (k!)^m exp(mk H_{r-1}),

  in particular whenever `m^(k-1) >= k! (e^2 r/k)^k`. So for each fixed rank r and block size `k >= 2` the inequality holds for all sufficiently large m. For `k = 2` it suffices that `m >= e^4 r^2/2`. The bound is explicit and applies to complex A. In view of Pate 1982 we do not claim that the qualitative phenomenon is new for real A.
* **Theorem 4.** If `rank A <= 2`, then `per(A) >= per(G)` for **all** `m, k >= 2`.
* **Proposition 5.** MI(m,k) implies `per(M_1 o ... o M_k) <= per(M_1)...per(M_k)` for PSD matrices `M_s` of order m, where o is the entrywise product. In particular MI(m,2) for all m contains Chollet's 1982 conjecture. Conversely, a structured class of A in every size follows from Chollet's inequality, whose full proof is claimed in arXiv:2612.07595.

**What is not proved.** MI-12 in general remains open. In particular MI(m,2) is open for `m >= 7` in rank at least 3 (outside Theorem 3), and MI(6,3) is open. No counterexample was found (Section 7; numerical evidence only).

Theorem 1 is computer assisted: a semidefinite program was solved numerically and the solution rounded to rational numbers. The proof uses only the rational data, which `verify.py` checks exactly. The other results are proved by hand, except that Theorem 4 uses Theorem 1 at `m = 5, 6`, `k = 2`. Corollary 2, and Theorem 4 for `k >= 3`, `m <= 5` and for `k = 2`, `m <= 4`, also rely on the literature (Lieb 1966 and Tubbenhauer's preprint arXiv:2611.22058v1), which we did not re-verify; `verify.py` does independently certify (3,2) and (4,2).

## 1. Setup for k = 2

Write `A` as the Gram matrix of vectors `x_1, y_1, ..., x_m, y_m` in a finite-dimensional complex Hilbert space `V`, with inner product conjugate-linear in the first slot; block i carries `x_i, y_i`. Put

    S_i = (x_i (x) y_i + y_i (x) x_i)/2   in Sym^2 V.

The support of `S_i` is contained in `P_i = span(x_i, y_i)`, and `dim P_i <= 2`. This is the only property of the packets used beyond symmetry.

**Tables.** Let `T_m` be the set of `m x m` nonnegative integer matrices with all row and column sums 2. For `M` in `T_m` let `T_M(S)` be the number obtained by taking one copy of each tensor `S_i` (rows) and one copy of each conjugate `conj(S_j)` (columns) and contracting `M_ij` legs of `S_i` with legs of `conj(S_j)`. Since the tensors are symmetric it does not matter which legs are used. `T_M` is a product of traces of the form `tr(S_a S_b^* S_c S_d^* ...)`. Two facts are immediate:

* (relabelling) `T_{pMp^{-1}}(S)` is `T_M` evaluated on the relabelled packets;
* (conjugation) `T_{M^T}(S) = conj(T_M(S))`.

**Lemma 1.1.** `per(A) - per(G) = sum_{M in T_m} w(M) T_M(S)`, where `w(M) = 4^m / prod M_ij!` if some entry of M equals 1, and `w(M) = 0` if all entries of M are 0 or 2.

*Proof.* `per(A) = sum over s in S_{2m} of <X, s X>` with `X = x_1 (x) y_1 (x) ... (x) x_m (x) y_m`. Reindexing the sum by the within-block swaps on both sides replaces X by `S_1 (x) ... (x) S_m`. A permutation s then contributes `T_M`, up to a global transposition that is harmless because w is transposition invariant, where `M_ij` counts the legs of packet i sent to packet j. The number of s with table M is `prod_i 2! prod_j 2! / prod M_ij! = 4^m/prod M_ij!`. Similarly `per(A_ij) = 2 <S_i, S_j>`, so `per(G) = 2^m sum_s prod_i <S_i, S_{s(i)}>`, which is the sum of `2^m T_M` over the doubled permutation matrices. For these `4^m/prod M_ij! = 4^m/2^m = 2^m`, so they cancel exactly. QED

## 2. The cone of squares

Fix `1 <= d < m`, put `q = m - d`, and call packets `1..d` *kets* and packets `d+1..m` *bent*. Let

    Xi = S_1 (x) ... (x) S_d (x) conj(S_{d+1}) (x) ... (x) conj(S_m).

A **half diagram** `h` with r caps contracts r pairs of legs, each pair consisting of one ket leg and one bent leg, and outputs the remaining `2d-r` legs in V and `2q-r` legs in `conj(V)` in a prescribed order. It is recorded by the d x q matrix B of cap multiplicities and the words listing the owners of the free V-legs and of the free `conj(V)`-legs. Write `h Xi` for the output.

**Lemma 2.1 (gluing).** For half diagrams `h1, h2` with the same `(d, r)`, `<h1 Xi, h2 Xi> = T_M(S)`, where `M = M(h1,h2)` has entries

* `M_{i,d+j} = B2_{ij}` and `M_{d+j,i} = B1_{ij}`;
* `M_{i,i'}` = number of V-output positions owned by i in h2 and by i' in h1;
* `M_{d+j,d+j'}` = number of `conj(V)`-output positions owned by d+j in h1 and by d+j' in h2.

*Proof.* The inner product conjugates `h1 Xi`, so the tensors that appear unconjugated are the kets of h2 and the bent packets of h1. Contracting output position by output position, and keeping the caps, gives exactly this list. QED

**Squares of type 0.** For a finite family `h_a`, integer combinations `v_a` of half diagrams, and a real PSD matrix X,

    sum_ab X_ab <v_a Xi, v_b Xi> >= 0.

**Squares of types 1 and 2 (support cuts).** Let e be the contraction of a distinguished V-output with a distinguished `conj(V)`-output.

**Lemma 2.2.** Let `P` be a subspace of V with `dim P <= 2`, let R be a Hilbert space, and let W be in `V (x) conj(P) (x) R` or in `P (x) conj(V) (x) R`. Then `||W||^2 >= (1/2) ||eW||^2`.

*Proof.* On `V (x) conj(P)` the functional e is the inner product with the vector `sum_i p_i (x) conj(p_i)`, for an orthonormal basis `(p_i)` of P. Its squared norm is `dim P <= 2`. Tensor with the identity of R and apply Cauchy-Schwarz. The other case is the same. QED

Therefore, if **all** half diagrams in the family have a distinguished `conj(V)`-output owned by **one fixed** bent packet (type 1), or **all** have a distinguished V-output owned by **one fixed** ket packet (type 2), then

    sum_ab X_ab ( <v_a Xi, v_b Xi> - (1/2) <e v_a Xi, e v_b Xi> ) >= 0.

*Remark.* The word "fixed" matters. Mixing distinguished legs owned by different bent packets would put W in `V (x) conj(P_i + P_j) (x) R`, where the correct constant can be 1/4 instead of 1/2. `verify.py` only generates families that obey the restriction.

The term `<e h1 Xi, e h2 Xi>` is again a `T_M`, given by Lemma 2.1 after turning the distinguished pair into one more cap.

**Lemma 2.3 (averaging).** Let c be the partition of `T_m` into classes under simultaneous relabelling and transposition. Suppose finitely many forms `Q_b(S) = sum_M q_b(M) T_M(S)` of types 0, 1, 2 satisfy, for every class C,

    sum_b sum_{M in C} q_b(M) = sum_{M in C} w(M).                              (2.1)

Then `per(A) >= per(G)` for all A with these parameters.

*Proof.* Each `Q_b` is real and nonnegative at every packet family S, in particular at every relabelled family. Average `sum_b Q_b` over all m! relabellings and take real parts, that is, average over M and `M^T`. The result is nonnegative. Its coefficient at M is the class average of `sum_b q_b`. By (2.1) this equals w(M), because w is constant on classes. By Lemma 1.1 the average is `per(A) - per(G)`. QED

## 3. Symmetry-adapted families and exact evaluation

The certificates use vectors of the form `v_a = E h_a`. Here E is a product of commuting (unnormalized) Young symmetrizers for the groups permuting

* the positions of the ordinary V-outputs and of the ordinary `conj(V)`-outputs;
* the labels of the ket packets and of the bent packets, omitting the fixed packet in types 1 and 2.

Each `v_a` is an explicit integer combination of half diagrams, so nonnegativity needs nothing about representations. The symmetrizers only make the data small.

**Lemma 3.1.** Let `B(phi, psi)` be the bilinear extension of the class of `M(h1,h2)` (or of its type 1, 2 version) to integer combinations. If a permutation g belongs to the groups above, then `B(g phi, g psi) = B(phi, psi)`. Hence `B(E h_a, E h_b) = B(h_a, E* E h_b)`, where `E*` replaces every g by its inverse.

*Proof.* Permuting output positions simultaneously in h1 and h2 does not change M. Relabelling packets inside the ket set or inside the bent set conjugates M, so its class is unchanged. Distinguished legs are preserved because the fixed packet is not moved. QED

`verify.py` evaluates the right side of Lemma 3.1 in integers.

## 4. Proof of Theorem 1

The certificate for a given m is a list of blocks `(d, r, type, shapes, half diagrams h_a, X)` with X a rational matrix. The script checks, exactly:

1. every X is positive definite (rational LDL^T elimination with all pivots positive);
2. each family obeys the restriction of Section 2, by construction of the list of half diagrams;
3. identity (2.1) holds for **every** class.

| m | tables in T_m | classes | blocks | total dimension | cuts (d, q) used |
|---|---|---|---|---|---|
| 3 | 21 | 8 | 4 | 7 | (2,1) |
| 4 | 282 | 25 | 11 | 27 | (2,2), (3,1) |
| **5** | 6210 | 82 | 28 | 83 | (3,2) |
| **6** | 202410 | 341 | 131 | 683 | (3,3), (4,2) |

By Lemma 2.3 this proves MI(5,2) and MI(6,2). The rows m = 3, 4 reprove known cases by the same method and serve as controls. QED

*Dimension.* V is arbitrary: no bound on its dimension enters. Only `dim P_i <= 2` is used, and this is automatic for 2 x 2 blocks.

*Relation to Tubbenhauer's method.* The bending of packets and the last-cap inequality of Lemma 2.2 are in the spirit of arXiv:2611.22058, which bends one packet for m = 3, 4 at k = 2. The new ingredients are to bend two or three packets at once, to use the full cone of squares generated by all half diagrams with the support restriction, and to average only at the end. For m = 5 bending two packets is enough. This avoids the obstruction found there, which concerns a decomposition that is positive for each single marked packet.

## 5. Proof of Corollary 2

Combine Theorem 1 with Tubbenhauer's Theorem 1A.1. For m = 6 his bound reads `2^k - 1 >= 330/18`, that is `k >= 5`, and his example covers `k = 4`. The case `k = 2` is Theorem 1. Monotonicity also gives a consistency check: MI(m+1,k) implies MI(m,k), by adjoining a block orthogonal to all others.

## 6. Results in all sizes

**Proof of Theorem 3.** Let the columns `x_1, ..., x_n`, `n = mk`, of a Gram factorization lie in `C^r`. If some `x_a = 0`, then A has a zero row. The corresponding block row of blocks has a zero row, so G has a zero row and both sides vanish. Otherwise put `c = prod ||x_a||^2 > 0`. Let z be a standard complex Gaussian vector in `C^r` and write `z = |z| u`. Then |z| and the uniform unit vector u are independent, and Wick's formula gives

    per(A) = E prod_a |<x_a, z>|^2 = E|z|^{2n} * E prod_a |<x_a, u>|^2,    E|z|^{2n} = (r+n-1)!/(r-1)!.

For a unit vector x, `|<x,u>|^2` has the Beta(1, r-1) distribution (it is identically 1 when r = 1) and `E log |<x,u>|^2 = -H_{r-1}`. Jensen's inequality for the exponential gives

    per(A) >= c (r+n-1)!/(r-1)! exp(-n H_{r-1}).

On the other side G is PSD (it is a Gram matrix of symmetrized products), so `per(G) = E prod_i |l_i|^2` with jointly Gaussian `l_i`. By Holder, `per(G) <= prod_i (E|l_i|^{2m})^{1/m} = m! prod_i G_ii`. Also `G_ii = per(A_ii) <= k! prod_{a in block i} ||x_a||^2`. So `per(G) <= m! (k!)^m c`, which gives the first criterion.

For the second criterion use `(r+n-1)!/(r-1)! >= n! >= (n/e)^n`, `m! <= m^m` and `H_{r-1} <= 1 + log r`. It suffices that `(mk/e)^{mk} >= m^m (k!)^m (er)^{mk}`. Taking m-th roots, this is `(mk)^k >= m k! (e^2 r)^k`, that is `m^{k-1} >= k! (e^2 r/k)^k`. QED

**Proof of Theorem 4.** Let r = 2, so `H_1 = 1`. The criterion of Theorem 3 is `R(m,k) >= 1` with

    R(m,k) = (mk+1)! / (m! (k!)^m e^{mk}).

*Case k = 2.* `R(m+1,2)/R(m,2) = (2m+3)/e^2 >= 1` for `m >= 3`, and `R(7,2) >= 1`. This settles `m >= 7`. The cases `m = 5, 6` are Theorem 1, and `m <= 4` is known (for m = 3, 4 it is also certified by `verify.py`).

*Case k >= 3.* For `m <= 5` use Tubbenhauer's theorem. Let `m >= 6`.

* Base: `R(6,3) >= 1`.
* Step in k at m = 6: `R(6,k+1)/R(6,k) = prod_{i=2}^{7} (6k+i)/((k+1)e)`. For `k >= 3` each factor is at least `(6k+2)/((k+1)e) >= 5/e > 1`.
* Step in m: `R(m+1,k)/R(m,k) = prod_{i=2}^{k+1} (mk+i) / ((m+1) k! e^k)`. The numerator is at least `(mk)^k`, and `mk/(m+1) >= 6k/7`. With `k! <= e sqrt(k) (k/e)^k` the ratio is at least `(6k/7)(6k)^{k-1}/(e sqrt(k) k^k) = 6^k/(7e sqrt(k)) > 1`.

The numerical base cases are checked in `verify.py` with a rigorous rational upper bound for e. QED

**Proof of Proposition 5.** Let `M_s` be the Gram matrix of `x^{(s)}_1, ..., x^{(s)}_m` in `V_s`, and let block i consist of `x^{(1)}_i, ..., x^{(k)}_i` in the orthogonal sum of `V_1, ..., V_k`. Then `A_ij = diag((M_1)_ij, ..., (M_k)_ij)`, so `per(A_ij) = prod_s (M_s)_ij` and `G = M_1 o ... o M_k`. Up to a simultaneous permutation A is the direct sum of the `M_s`, so `per(A) = prod_s per(M_s)`. This proves the first assertion.

For the converse direction, let A be such that block i consists of vectors `x^{(s)}_i` in `V_s`, `s = 1, ..., t`, with multiplicity `k_s` in `{1, 2}` independent of i and the `V_s` mutually orthogonal (so `k = sum k_s`). Assume Chollet's inequality `per(M o N) <= per(M) per(N)` for PSD matrices of order m. Then `per(A) >= per(G)`. Indeed, let D be the set of s with `k_s = 2`. Then

    per(G) = 2^{m|D|} per( o_{s not in D} M_s  o  o_{s in D} (M_s o M_s) )
          <= prod_{s not in D} per(M_s) * prod_{s in D} 2^m per(M_s)^2
          <= prod_{s not in D} per(M_s) * prod_{s in D} per(J_2 (x) M_s) = per(A).

Here `J_2` is the 2 x 2 all-ones matrix. The first inequality iterates Chollet's inequality. The second is Pate's inequality `per(J_2 (x) M) >= 2^m per(M)^2` (1984; also reproved in arXiv:2611.22058). QED

Chollet's inequality for all orders is claimed by T. Zhang (arXiv:2612.07595, December 2026), who also cites an earlier claimed proof by Liu. We have read Zhang's argument but not audited it, and the converse half of Proposition 5 should be regarded as conditional on it. Nothing else in this manuscript depends on it. In the other direction, Theorem 1 gives another proof of Chollet's inequality for orders at most 6, which is a range where earlier proofs were already reported.

## 7. Numerical exploration (not part of any proof)

Gradient descent on `per(A)/per(G)` over complex Gram factors, from random starts, gave no value below 1. The smallest ratios found were as follows.

| (m,k) | rank bound: smallest ratio found |
|---|---|
| (5,2) | 2: 16.29; 3: 5.22; 4: 2.0718; 5, 6, 8: approaches 1 |
| (6,2) | 2: 56.1; 3: 14.4; 4: 5.51; 6: 1.005, still decreasing when stopped |
| (7,2) | 2: 228; 3: 45.2 |
| (8,2) | 2: 1073; 3: 147 |
| (6,3) | 2: 31296; 3: 633 |
| (7,3) | 2: 1.15e6 |

For `k = 2` the infimum appears to be 1, approached when the blocks become mutually orthogonal. For rank `m - 1` the value found was 2.0718, close to `9 - 4 sqrt(3)`. These runs are short and only suggest that a counterexample, if one exists, is not easy to find. Larger rank bounds for `m >= 7`, and structured families for `k >= 3`, were not explored systematically.

## 8. Scope and limits

* The semidefinite method is finite for each (m,k). We do not have a uniform certificate in m, and by Proposition 5 such a certificate for k = 2 would contain Chollet's conjecture.
* A numerical search for a certificate at (7,2) was started and stopped without success. It used the cut (4,3) only, by column generation over 1028 candidate blocks (422 active when stopped). The best margin was still clearly negative. This was a partial search with one cut and says nothing about the truth of MI(7,2).
* Theorem 3 needs m large compared with the rank. When the rank is of order m or more, which includes the neighbourhood of the equality cases with mutually orthogonal blocks, it says nothing.
* The threshold `2^k - 1 >= Theta(m^2)` of arXiv:2611.22058 for unrestricted rank is not improved here for large m.
* Open: MI(m,2) for `m >= 7`, MI(6,3), and all `(m,k)` with `m >= 7` outside Tubbenhauer's range, except in the rank ranges of Theorems 3 and 4.

## 9. Reproduction

    python3 -IB verify.py      # exit 0, ends with ALL CHECKS PASSED
    python3 -IBO verify.py     # exit 2: refuses to run with assertions disabled
    python3 -IBOO verify.py    # exit 2: same

Besides the certificates, the script tests the conventions on exact Gaussian-integer data: Lemma 1.1 for m = 2, ..., 5; Lemma 2.1 and its capped version by explicit tensor contraction; and, for m = 3 in dimension 3, the complete chain from explicit squares to `per(A) - per(G)`.

## References

* D. Tubbenhauer, *Positivity in symmetric webs and block permanents*, arXiv:2611.22058v1.
* I. M. Wanless, *Lieb's permanental dominance conjecture*, arXiv:2202.01867 (Conjecture 3 and the discussion after it).
* F. Zhang, *An update on a few permanent conjectures*, Special Matrices 4 (2016), 305-316, arXiv:1608.02844.
* E. H. Lieb, *Proofs of some conjectures on permanents*, J. Math. Mech. 16 (1966), 127-134.
* T. H. Pate, *Inequalities relating groups of diagonal products in a Gram matrix*, Linear Multilinear Algebra 11 (1982), 1-17 (cited here through the two papers above).
* T. H. Pate, 1984 inequality `per(J_2 (x) M) >= 2^m per(M)^2`, as cited in arXiv:2611.22058.
* J. Chollet, *Is there a permanental analogue to Oppenheim's inequality?*, Amer. Math. Monthly 89 (1982), 57-58.
* T. Zhang, *A solution to Chollet's permanent conjecture*, arXiv:2612.07595.
* OpenProblemsInNLA, entry MI-12, https://github.com/ajt60gaibb/OpenProblemsInNLA
