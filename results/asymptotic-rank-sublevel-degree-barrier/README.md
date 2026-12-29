# Superlinear polynomial-degree obstruction for asymptotic tensor rank via simultaneous Schur clusters

Theorem, 2026-12-29. Ordinary three-tensors over fields of characteristic zero. The general estimate applies to any established universal cubic asymptotic-rank upper bound. The quantitative exponent below uses the explicitly identified December 2026 universal asymptotic-rank theorem; it does not assert a new matrix-multiplication exponent or an unconditional verification-complexity result.

## Result

Write A(T) for asymptotic tensor rank, and let H_d(k) be the infimum of real r such that every nonzero homogeneous polynomial of degree k on the format d x d x d is nonzero at some tensor T with A(T) <= r. Suppose the universal cubic upper bound A(S) <= s^a holds for all s, where 1<a<2. Then

```
              H_d(k) <= min{k, d^a, C_a d^(2-a) k^(a-1)},    d <= k <= d^2,
              H_d(k) <= k                                 ,    1 <= k < d,
              H_d(k) <= d^a                               ,    k > d^2,
              C_a = 16 + 8192/(a-1).
```

In particular, for fixed 0<b<a-1 and any fixed c>0, every nonzero polynomial equation vanishing on the set {T : A(T)<=c d^(1+b)} has total degree

```
              Omega_(a,b,c)(d^(1+b/(a-1))).
```

With the universal exponent a=2/sqrt(3) from Alman, Conner, Michałek and Vassilevska Williams (ACMW), the degree exponent is 1+(3+2 sqrt(3))b. At the square-matmul asymptotic-rank scale d=n^2, r=c d^(9/8), this rules out every nonzero equation of degree below Omega(d^((11+2 sqrt(3))/8)) = Omega(n^((11+2 sqrt(3))/4)). The d exponent is approximately 1.808, whereas the previously established all-equation border-rank bound at r=d^(9/8) has d exponent 1.25. For a fixed 0<c<1, this in particular obstructs low-degree asymptotic-rank certificates at that sublevel scale. It does not improve the matrix-multiplication exponent. For r=d^(a-epsilon), with fixed 0<epsilon<a-1, the new degree exponent is 2-epsilon/(a-1). This is an obstruction for polynomial equations of **asymptotic-rank** sublevels, not just equations of finite secant varieties, and is not limited to any rank-method or to low-degree flattenings.

No claim of a matching degree upper bound, or of a new asymptotic-rank upper bound for the full tensor space, is made. The argument does not require the sublevel to be algebraic. Sublevel algebraicity over C was previously established by Christandl et al. The construction below gives an entirely explicit set of sum-of-oblique-block parameterizations sufficient for hitting all these polynomials.

## 1. Setup and the tail transposition lemma

First work over C with fixed Hermitian inner products. Let $V=V_1\otimes V_2\otimes V_3$, all dimensions d. Polarize the nonzero homogeneous polynomial F into its associated nonzero symmetric form, and represent it by Hermitian pairing with a nonzero tensor $\psi\in V^{\otimes k}$ invariant under simultaneous permutation of the k slots. A contraction of already selected clusters leaves a nonzero vector on the remaining p slots invariant under simultaneous permutations of these p slots. More generally other slots may be held as an ancilla.

We use the following grouped Jucys--Murphy inequality already proved in the earlier characteristic-zero all-equation secant-degree barrier (public commit fa7992888f3463095e5e03c3f8ccc93264b90a57). Here is a self-contained recap for the special one-site case needed in this paper.

Let $G,K$ be physical spaces, dim G=d, and consider a vector in $G_0\otimes (G\otimes K)^{\otimes L}\otimes E$ invariant under simultaneous permutations of the L tail pairs. The ancillary space E is arbitrary. Let U_j swap G_0 and the G at tail position j. Then

$$
 \sum_{j=1}^L \langle\psi,U_j\psi\rangle\ \ge -d\|\psi\|^2.                 \tag{1}
$$

Indeed, Schur--Weyl duality decomposes the tail G sites into symmetric-group irreducibles indexed by partitions $\lambda\vdash L$ of height at most d. Tail simultaneous invariance pairs only equal irreducible types on G and K (symmetric-group irreducibles are self-dual). The operator $\sum_j U_j$ is the class sum of transpositions on L+1 G sites minus the corresponding class sum on the tail L G sites. The branching rule gives the content of the newly added box as each eigenvalue on a given tail isotypic component. Its content is at least minus the height of $\lambda$, hence at least -d. Both the choice of G_0 and arbitrary entanglement with E are harmless. This proves (1); in the application G is one of the three tensor factors and K is the product of the other two. Unlike the prior rank-one cluster argument, we will use (1) with alternating signs, then simultaneously control all three Schur heights rather than projecting each cluster onto pure powers.

## 2. Simultaneous Schur-height control by alternating projections

Fix p active slots with a nonzero simultaneously symmetric vector $\psi$. For a subset J and a mode i, write Alt_J^i for the normalized orthogonal alternating projector for permutations of those slots in mode i alone. These are standard symmetric-group projections, unrelated to an alternating-algebra multiplication algorithm.

For fixed S of a slots, j outside S, the signed coset identity is

$$
 \operatorname{Alt}_{S+j}^i=\frac{1}{a+1}\left(I-\sum_{s\in S}(s,j)_i\right)\operatorname{Alt}_S^i.
$$

Nested projection and self-adjointness give, with $v=\operatorname{Alt}_S^i\psi$,

$$
 \|\operatorname{Alt}_{S+j}^i\psi\|^2=\frac{1}{a+1}\left(\|v\|^2-\sum_{s\in S}\langle v,(s,j)_i v\rangle\right).
$$

The vector v remains simultaneously symmetric in the p-a tail slots. Apply (1), separately for every distinguished slot s, average over the p-a choices of j, and recursively average over S. Starting from the singleton projector I, the result for a uniformly chosen q-subset J is

$$
 \frac{\mathbf E_J\|\operatorname{Alt}_J^i\psi\|^2}{\|\psi\|^2}
 \le \frac{1}{q!}\prod_{a=1}^{q-1}\left(1+\frac{ad}{p-a}\right)=:E_{p,d}(q).    \tag{2}
$$

This is an upper bound, because the sign in the coset identity is negative. In particular no positive correlation between different modes is assumed.

Now choose an m-subset M of active slots and write $B^i_{M,q}$ for the orthogonal projection in mode i onto the sum of the Schur--Weyl types for S_m whose partitions have at least q rows. Then the following operator inequality holds on arbitrary tensors, with any ancillary factors:

$$
 B^i_{M,q}\ \preceq\ \sum_{J\subseteq M,\ |J|=q}\operatorname{Alt}^i_J .         \tag{3}
$$

To see this, the sum on the right is central in the group algebra of S_m. Its eigenvalue on the irreducible Specht type $\lambda\vdash m$ is

$$
 \binom{m}{q}\frac{f^{\lambda/(1^q)}}{f^\lambda},
$$

where f^lambda is the number of standard tableaux and the numerator counts standard skew tableaux after removal of the q-box first-column partition (zero if it is not contained in lambda). This is just the restriction branching rule: the sign-isotypic rank of the normalized S_q projector in a single copy of the Specht module is f^{lambda/(1^q)}. When lambda has at least q rows, map any standard tableau of lambda to the set of numbers in these q boxes (the order within the column is forced) and to the relative-order tableau on the remaining skew shape. This map is injective, so

$$
 f^\lambda \le \binom{m}{q} f^{\lambda/(1^q)}.
$$

Hence the central eigenvalue is at least one on bad types and zero on good types. This proves (3). If m<q, the bad projector is zero, with the right side an empty sum.

Averaging (3) over uniformly chosen M and using (2) gives

$$
 \mathbf E_M\sum_{i=1}^3\|B^i_{M,q}\psi\|^2\le 3\binom{m}{q}E_{p,d}(q)\|\psi\|^2.    \tag{4}
$$

The three projectors refer to distinct physical modes and commute. Therefore if

$$
 3\binom{m}{s+1}E_{p,d}(s+1)<1                                                  \tag{5}
$$

(or m<=s), there is an M for which the simultaneous good projector $\prod_i(I-B^i_{M,s+1})$ does not kill psi. Indeed the complement of the product is at most the sum of the complementary projections, and some M has total bad squared norm strictly less than the norm of psi. The same proof gives a rectangular variant with dimensions d_i, heights s_i, and the sum of the three individual expressions instead of the factor three.

## 3. From a nonzero good Schur cluster to one low-asymptotic-rank tensor

For each mode i, the linear span of $W^{\otimes m}$ over s-dimensional subspaces W of V_i is exactly the sum of the local Schur types of height at most s. One way to see the equality is by Schur--Weyl duality: for a fixed coordinate s-space, the W^tensor-m has exactly these irreducible types with nonzero multiplicity. Its GL(V_i) orbit spans the full corresponding Schur module for every such type; the symmetric-group multiplicity space is already entire on W^tensor-m. The reverse inclusion holds since taller Schur modules vanish in s variables.

The simultaneous good cluster space is the tensor product of these three spans (ancilla untouched). Consequently if (5) holds, some actual subspaces $W_1,W_2,W_3$, each of dimension at most s, have the property that the projection of psi onto

$$
 (W_1\otimes W_2\otimes W_3)^{\otimes m}\otimes\text{tail}
$$

is nonzero. This uses only the elementary fact that products of spans span the product, not any assumption about independent mode-type distributions. Each chosen projection acts identically at every slot in M; hence this nonzero vector remains simultaneously symmetric on M. The powers T^{tensor-m} of tensors T in W_1 tensor W_2 tensor W_3 span the symmetric mth power in characteristic zero (polarization). Thus there is a literal tensor T in that format whose contraction against the m clustered slots leaves a nonzero vector on the tail. For the cubic universal upper, A(T)<=s^a. This step uses **arbitrary** tensors in an s x s x s block, not only rank-one tensors.

Repeat with the remaining p-m slots. The iteration can be adaptive in the choice of actual W_i and tensors, but the list of cluster lengths and dimension bounds below is fixed by d,k. At termination a nonzero mixed polarized value $F^{pol}(T_1^{[m_1]},...,T_J^{[m_J]})$ is obtained, where the exponent in brackets denotes m_j repetitions. Since F^{pol} is symmetric, the coefficient of $\prod_j z_j^{m_j}$ in $F(\sum_j z_jT_j)$ is the nonzero polarized value times the nonzero multinomial integer. Hence F(\sum_j z_j T_j) is not identically zero, and some scalar specialization gives a tensor B with F(B) != 0.

Asymptotic rank is subadditive under this literal sum, even for overlapping block subspaces. For completeness, if eps>0, choose for each fixed T_j a constant C_j such that $R(T_j^{\boxtimes h})\le C_j(A(T_j)+\epsilon)^h$ for all integers h>=0, using submultiplicativity and any fixed power sufficiently close to A(T_j). Expand (sum z_j T_j)^boxtimes-N and group by types of the summand labels. Local permutations are free and submultiplicativity of finite rank bounds the result by (product C_j)(sum_j(A(T_j)+eps))^N. Taking Nth roots and eps->0 yields A(B)<=sum_j A(T_j). This bound does not require asymptotic-rank additivity or disjoint input/output banks.

The proof thus gives an exact, dimension-only clustering rule (5) and a general cost upper bound by the sum of A upper bounds on the selected rectangular blocks. We next optimize a simple balanced choice at every p; this suffices for the stated new exponent.

## 4. Adaptive balanced clustering and all-regime bounds

For d<=k<=d^2, while p>=16d set

$$
 s=\lfloor p/(16d)\rfloor,\quad q=s+1,\quad m=\max(1,\lfloor q^2/128\rfloor).
$$

We have s>=1, s<=d, q<=p/(8d), qd/(p-q)<=1/7, m<=p, m>=q^2/256>=s^2/256, and s>=p/(32d). If m<q the cluster condition is automatic. Otherwise (2) is at most 2^q/q!, because for a<q, ad/(p-a)<=1/7. The elementary inequalities $\binom m q\le (em/q)^q$ and $q!\ge(q/e)^q$, and e^2<8, give

$$
 3\binom m q E_{p,d}(q)\le 3(2e^2 m/q^2)^q\le 3(1/8)^q <1.
$$

Here m=floor(q^2/128) when m>=q (the max-with-one exception cannot occur since q>=2). Thus every chosen block is valid. Its cost satisfies

$$
 s^a \le 256m s^{a-2}\le 8192m(d/p)^{2-a}.
$$

Because a-1 is in (0,1), concavity gives

$$
 p^{a-1}-(p-m)^{a-1}\ge(a-1)m p^{a-2}.
$$

Summing over the same decreasing p sequence shows that all these blocks cost at most $8192 d^{2-a}k^{a-1}/(a-1)$. Spend at most 16d more on the remaining individual pure slots of the symmetric polarization (pure tensors span V). This is at most an additional $16d^{2-a}k^{a-1}$ when k>=d. It proves the claimed C_a bound. Independently using singleton clusters gives H_d(k)<=k, and the full d-space gives H_d(k)<=d^a for every k. For k<d the former is sharp: a standard flattening rank-k minor is a degree-k nonzero polynomial vanishing on every tensor with A(T)<k, since flattening rank is a lower bound for A. This observation is only about polynomial equations, not an algorithm for constructing or evaluating minors.

All growth exponents follow directly by solving $C_a d^{2-a}k^{a-1}\le c d^{1+b}$. For sufficiently large d the resulting k is between d and d^2 if 0<b<a-1. Thus every nonzero homogeneous polynomial up to that degree (e.g. floor of half the threshold) has a witness in the sublevel and cannot be an equation. A polynomial vanishing on an asymptotic-rank sublevel cone has all homogeneous components vanishing there by scalar specialization over an infinite field. This proves the total-degree obstruction. In particular we are not taking an infimum over a restricted class of equations.

**Arbitrary characteristic-zero fields.** All construction parameters (the three linear maps per block, its local entries, and the z_j) enter as a polynomial map defined over the base field. The finite set of coefficients of F generates a characteristic-zero field admitting an embedding in C. The complex proof shows that the pullback of F along the fixed block-parameterization is a nonzero polynomial. Hence it is nonzero over the original field and has a nonzero specialization there, since that field is infinite. The universal cubic AR estimate, when invoked, is needed over the original field. The directly cited ACMW Theorem 1.1 indeed holds over every field. This transfers the claimed obstruction to all characteristic-zero fields; no positive-characteristic polarization or mixed-characteristic argument is asserted.

## 5. Prior art, exact fixture, and limitations

* Kaski--Michałek, *A Universal Sequence of Tensors for the Asymptotic Rank Conjecture*, ITCS 2025, Theorem 8 and Section 5, https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/html/LIPIcs.ITCS.2025.64/LIPIcs.ITCS.2025.64.html . They give the conversion from absence of bounded-degree equations on low-asymptotic-rank sets to a full-format AR upper bound, and study finite secant equations; they do not give the present simultaneous-height degree lower estimate. Their conversion does not yield a stronger ordinary MM exponent from this estimate; no such claim.
* Christandl--Hoeberechts--Nieuwboer--Vrana--Zuiddam, *Asymptotic tensor rank is characterized by polynomials*, https://arxiv.org/abs/2411.15789 (v2, June 7 2026), establish existence of finite polynomial characterizations of the sublevels, not the degree barrier here.
* Lee, *Asymptotic rank bounds: a numerical census*, https://arxiv.org/abs/2601.08119 (January 2026), implements Kaski--Michałek by finite numerical implicitization of secant equations.
* Alman--Conner--Michałek--Vassilevska Williams, *The sharp universal exponent for asymptotic tensor rank*, https://hexagonmath.org/pdf/2612.05793v1 (December 2026), Theorem 1.1 gives the exact universal upper a=2/sqrt(3), over every field. The numerical exponent consequences of this package are conditional on that named recent preprint; the symbolic theorem is proved for any given universal cubic upper a in (1,2). These are bounds about asymptotic rank, not ordinary finite rank.
* The grouped Jucys--Murphy tail bound (1) is credited to our previous public all-polynomial finite-secant degree barrier, fa7992888f3463095e5e03c3f8ccc93264b90a57. The key new step here is the signed upper recurrence (2), the deterministic Specht eigenvalue domination (3) and its simultaneous all-mode consequence (4)--(5); these turn a polarized polynomial into a sequence of arbitrary low-dimensional blocks rather than pure powers, with a nonlinear new exponent cost ledger. No prior equal-scope asymptotic-sublevel degree estimate found in the direct arXiv, ECCC, Hexagon and GitHub search through December 29, 2026. Standard symmetric-group branching and Schur--Weyl results are used as such; they are not claimed new.

`verify.py` uses exact integers and fractions, tests literal signed-coset projector identities and norm recurrences on simultaneous symmetric tensors, actual grouped swap averages, tableau injection/eigenvalue counts, block guard and adaptive cost inequalities, and independent literal mixed-polar coefficient controls. See `verified.json` for counts. `replay.sh` streams a fresh result and compares bytes. These finite checks are controls, not a substitute for the general proof.

The accompanying fixture records 1,726,453 exact integer/fraction controls, including 446 nontrivial joint-height union guards, 62,646 Specht central-eigenvalue checks, 1,620 literal coset and norm checks, and 688,590 exact cost-power inequalities. The proof and three fixture/replay files were independently reviewed and the default-Python replay reproduced the recorded JSON byte for byte. The finite controls check these scoped identities and inequalities; the general theorem is established by the proof above.
