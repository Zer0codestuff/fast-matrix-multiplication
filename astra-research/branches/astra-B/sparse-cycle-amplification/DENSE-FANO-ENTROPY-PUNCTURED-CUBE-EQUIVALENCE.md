# Exact entropy equivalence for the dimension-unrestricted Fano bank

Use any binary vector space G and jointly distributed G-valued
T,U1,U2,U3 (no independence, uniformity, or determinism assumptions).
Put Z_a=T+sum_i a_i U_i for each nonzero a∈F2^3. The following
statements are equivalent:

1. All finite-dimensional nonlinear selectors of t, with t
   ranging over the *whole* binary label space, have
   product_a |im Z_a| ≥ |G|^3.
2. Every joint law just described satisfies
   sum_a H(Z_a) ≥ 3 H(T), with Shannon entropies in bits.
3. For every L, if a common S⊂F2^L contains all seven nonzero-role
   vertices of some affine 3-cube anchored at each t∈F2^L, then
   |S| ≥ 2^(3L/7). Degenerate cubes are allowed. For t outside S,
   a witness must in fact be nondegenerate, since a kernel role
   would give t itself as one of the seven vertices.

These are equivalent statements, not claimed true here. The proof
reduces finding a violation to an entropy search even on small,
nonuniform and partially supported distributions, followed by
explicit whole-label amplification. It also gives infinite
violating dimensions for every strict entropy witness.

## 1. Typical set, linear compression, whole-label covering

2 implies 1 by uniform T and H(Z_a)≤log_2 |im Z_a|. Conversely
let Δ=3H(T)−sum_a H(Z_a)>0, and choose 0<ε<Δ/14.
For n independent samples take the joint event that the sequences
are individually weakly typical for T and each Z_a at tolerance ε.
Its probability tends to 1 by the law of large numbers even when
the coordinates inside one sample are correlated. Every accepted
T^n string has marginal probability ≤2^(−n(H(T)−ε)). Hence the
set A of accepted first strings, each with at least one underlying
joint tuple, has cardinal ≥(1/2)2^(n(H(T)−ε)) for large n. For
each such first string keep any one joint witness. Every accepted
Z_a^n string belongs to a set B_a of cardinal ≤2^(n(H(Z_a)+ε)),
because each qualifying string has probability at least the
reciprocal of that number.

Remove zero from A for the next pairwise-independence step. Define
d=floor(n(H(T)−2ε)) and choose a uniformly random linear map
P:G^n→F2^d. For every target q, the number of preimages in A\{0}
has mean μ=|A\{0}|/2^d and variance at most μ: two different
nonzero binary vectors are linearly independent. Chebyshev gives
probability of a missing q at most 1/μ. In particular there is a
P with projected A missing at most that fraction, where
μ≥2^(nε)/3 for n large. Either this also proves P surjective once
the fraction is smaller than one half, or no surjectivity need
be assumed until the covering step.

A fixed number k of translations of P(A\{0}) cover all F2^d:
take k>d/log_2 μ. Independently random translates leave at most
2^d μ^(−k)<1 uncovered points in expectation, so some tuple of
translates covers. Since d=O(n) and log μ=Ω(n), this k is bounded
independently of n. Both the projection and covering can be
chosen by finite exhaustive search; no efficiency guarantee.

For each q choose one covering translation v and one witness
(T^n,U^n_i) with P(T^n)=q+v. Use h_q(a)=sum_i a_i P(U_i^n).
Its output at role a is P(Z_a^n)+v. Every full-label selector
support is contained in the union of k translates of P(B_a),
so the product is at most k^7 2^(n(sum H(Z_a)+7ε)),
strictly below 2^(3d), for large n. The gap after losing 6ε in
the exponent of 2^(3d) is at least Δ−13ε>0. A rolewise translate
if desired normalizes h_0=0 without changing cardinalities.
All maps here act on combinatorial labels only.

The method is a Fano/product specialization of established
arithmetic-Kakeya entropy technology: Ben Green, *On the
arithmetic Kakeya conjecture of Katz and Tao*, J. Anal. Math.
DOI 10.1007/s10998-018-0270-z, §6 and Appendix A, already uses
tensor-typical sets, random projection and covering by
translations in a different projected-linear-forms problem.
We claim no novelty for those devices. Corollary 3 of
*Generalized Arithmetic Kakeya*, arXiv:2411.13395, is also a
related entropy/cardinality context, not a proof of this Fano
inequality.

## 2. A single common punctured-cube set after exact symmetrization

1 trivially implies 3 by taking separate supports all contained
in S. Conversely take any violating selector in dimension L.
Tensor a copy over every one of the 168 permutations of roles
induced by GL(3,2), and repeat that block n times. This is the
same architecture: each axis block uses a permuted linear h,
and each nonzero role appears exactly 24 times in the orbit of
any fixed role. In dimension 168Ln all seven support sizes are
therefore the same (product_a s_a)^(24n). The union of those
seven sets is a common punctured-cube set of size no greater
than 7 (product_a s_a)^(24n), strictly below 2^(3·168Ln/7)
for n large. Thus 3 implies 1. The equality exponent is
attainable asymptotically by symmetrizing the linear diagonal
selector h_t(a)=f(a)t for a nonzero binary functional f.

## 3. A fully excluded entropy-search lane: affine-independent T support

Any witness under an arbitrary joint law can first be made
deterministic on T without increasing sum H(Z_a): represent the
conditional law of triples U given T as a random deterministic
selector with choice parameter independent of T. Concavity of
H projects the mixture to an upper bound on the average of
the deterministic scores, so some component is no worse.

Now assume the distinct t in the support of this deterministic
law are affinely independent. In each nonempty subset of k
input atoms, the differences to any selected atom form a
k−1-dimensional independent family. Interpolate the seven role
maps linearly on those differences. They constitute an affine
matrix pencil in a with rank k−1 at role zero. Use a linear
projection to k−1 output coordinates invertible at zero; its
determinant has degree ≤k−1 and multiplicity ≥k−1−r_a at a,
where r_a is the affine rank of the role image. Summing
multiplicities over the eight cube points (binary multiplicity
Schwartz–Zippel) gives sum r_a≥3(k−1). Thus the bipartite
incidence from atoms to their seven role-value labels obeys
```
                     |neighbors(A)| ≥ 3|A|+4
```
for every nonempty atom subset A. This is stronger than just
injectivity of the seven-coordinate tuple.

Let the atom probabilities be p_i. Concatenate the probability
vectors of all seven Z_a (each role-value is a separate entry),
and compare it with the vector containing four entries 1 and
three copies of each p_i. Both have total 7; pad zeros as
needed. For any set of m≥4 marginal entries, let d_i be the
number of chosen labels incident to atom i, e_i=7−d_i.
Choose A={i:e_i<3}. If A is nonempty then
3|A|+4 ≤ |neighbors(A)| ≤ m+sum_{i∈A} e_i,
so sum_i(3−e_i)_+≤m−4. Its probability mass is
```
     sum_i p_i d_i ≤ 4 + sum_i p_i (3−e_i)_+
                  ≤ 4 + sum of the m−4 largest copied p entries.
```
If A is empty the 4 bound suffices. For m<4 use each entry≤1.
This is the majorization comparison for all partial sums.
Concavity of −x log_2 x now proves sum_a H(Z_a)≥3H(T).
So any entropy violation must genuinely use affine dependence
among its input atoms; no claim that this alone excludes it.

### Forced dependence, not accidental physical dependence

For a fixed deterministic finite selector, construct its universal
binary realization: introduce four vector generators per atom for
T,U1,U2,U3, and quotient their free binary vector space by exactly
the linear equations asserting equality of two same-role labels
whenever they are actually equal. The evaluation onto the original
span descends to a linear map, so the lifted role labels are equal
exactly when the original labels are equal; the lifted T atoms
remain distinct. All marginal entropies are unchanged.
Consequently the affine-independent criterion excludes a candidate
unless there is an affine T-dependence already *forced by same-role
collisions*. It is not enough for the embedding of the original
t atoms to accidentally have low affine rank.

### Exact four-atom check

The entropy inequality holds whenever T has at most four atoms.
If affine-independent this is proved above. Otherwise at most four
distinct binary points lie in a binary affine plane of dimension
two. After making the law deterministic, normalize translations
and project the physical label space linearly onto that plane,
fixing T. Role entropies can only decrease in this lower-dimensional
projection, so it suffices to check a selector on F2² and any law.
The exact enumerator fano_q4_entropy_partitions.py visits 64³
normalized maps, producing 1029 distinct multiset partition
profiles, 94 modulo permutations of the atoms. The supplied
fano_q4_entropy_shannon_certificate.py --verify checks a rational
nonnegative combination of elementary partition entropy
inequalities for each profile; all 94 pass. See
FANO-Q4-ENTROPY-SHANNON-CERTIFICATE.json. The rational checker needs
no LP package. This covers all real probabilities, not an entropy
grid or an assumption of equal frequencies.
