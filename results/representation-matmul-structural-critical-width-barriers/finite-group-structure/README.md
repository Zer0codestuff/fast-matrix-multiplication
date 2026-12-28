# A uniform polynomial barrier for critical thin matrix multiplication through a full finite-group convolution

28 December 2026. **Theorem.** Let G be any finite group, let g=|G|, and suppose subsets A,B,C of sizes a,b,c satisfy the usual (single-triple) triple product property. Put D=max(ab,ac,bc), V=abc, k=min(a,b,c)=V/D. Write d_i for the complex irreducible character degrees of G. Then, unconditionally, for every alpha>0,
```
sum_i d_i^(2+alpha) >= g max(1,(V/g)^(alpha/24))
                    >= D k^(min(alpha/24,1)).                     (1)
```
For nilpotent G replace alpha/24 by alpha/16 (with the same cap at one in the second expression). For abelian G, g>=V.

Assuming the named 24 November 2026 OpenAI square asymptotic-rank theorem over C and the standard asymptotic spectral theorem, the geometric border rank, exact bilinear rank, and formal arithmetic work of **full arbitrary-input group convolution** obey respectively
```
BR(C[G]) >= D k^(1/96),
R(C[G])  >= D k^(1/96),
work(C[G])>= (1/2) D k^(1/96).                                    (2)
```
The formal work bound counts nonscalar multiplication and division gates, not just Fourier-block implementation cost. For an ordinary critical thin product of shapes N by floor(sqrt N) by N, the full finite-group convolution route therefore requires Omega(N^(2+1/192)) arithmetic work. This covers ALL finite groups, arbitrary character degree distributions, growing or non-growing group algebras, and arbitrary formal full-convolution algorithms; no assumption of using an FFT or uniformly small irreducibles.

More generally, any rectangular coordinate-box computation of the N by K by N multiplication by single-TPP full convolution for each box, with the elementary triple monomials covered by its boxes, has work at least (1/2) N² K^(1/96), irrespective of shell sizes or box overlap. The unconditional character-cost inequality (1) is independent of the late-2026 arithmetic rank theorem. The actual work/border-rank consequence (2) is explicitly conditional on that named result. These are restrictions of a **specific group-theoretic route**, not a new lower bound on ordinary matrix multiplication. NOT a bound on simultaneous TPP (STPP), partial/restricted convolution, arbitrary linear tensor restrictions, polynomial degeneration, or finite/infinite group algorithms which need not evaluate full group multiplication. No claim for modular group algebras when the characteristic divides |G|. For a universal all-ring implementation, the complex full-convolution lower bound is sufficient.

## 0. Direct state of the art and scope

* Cohn–Umans, 2003, introduced the triple product property and full group-algebra multiplication reduction. Cohn–Kleinberg–Szegedy–Umans, [FOCS 2005](https://people.csail.mit.edu/virgi/6.890/papers/groupmatrix.pdf), Definition 1.3, Theorems 1.6 and 1.8: single TPP reduction and square exponent character-degree bound; Sections 5 and 7 explicitly distinguish simultaneous TPP and its wreath-product conversion. That conversion inserts large factorial factors in all three dimensions; the theorem here is NOT a restriction on such STPP algorithms with their own partial/support structure.
* [Blasiak–Cohn–Grochow–Pratt–Umans, Matrix multiplication via matrix groups](https://arxiv.org/abs/2204.03826), ITCS 2023, uses a representation-theoretic obstruction in terms of the *smallest nonlinear* irreducible degree, with applications to groups of Lie type. The finite-group proof in this article is not an application of an assumption on that parameter. [Cohn et al., Finite matrix multiplication algorithms from infinite groups](https://arxiv.org/abs/2410.14905), ITCS 2025, gives a broader separation framework computing required coefficients from finitely many representations of an infinite group, rather than necessarily full group multiplication; excluded here. [Christandl et al., Barriers for rectangular matrix multiplication](https://link.springer.com/article/10.1007/s00037-025-00264-9), 2025, treats laser-style and related tensor routes. [On the triple product property for subgroups of finite nilpotent groups of class 2](https://arxiv.org/abs/2602.15796) gives different bounds on subgroup TPP ratio, not arbitrary groups/subsets and arbitrary full-convolution work. The bounded-exponent cap-set/STPP barriers and irreversibility approaches are not asserted equivalent.
* The stationary tensor-product Markov chain is classical; see Fulman–Larsen–Tiep, [arXiv:2407.12713v1](https://arxiv.org/html/2407.12713v1), Eq. (1.1) and Lemma 2.2(ii). We credit this coupling; the use of its degree-product guard to control the Plancherel log moment, then abelian index and single-TPP volume, is the argument here. Restriction/induction Markov chains are likewise standard (Fulman, [arXiv:math/0307053](https://arxiv.org/abs/math/0307053)).
* Guralnick and Robinson's commuting-probability inequality cp(G)<=|G:F(G)|^(-1/2), with Fitting subgroup F(G), and the Isaacs–Passman nilpotent abelian-index theorem: see the exact uses and statements in Cossey–Halasi–Maroti–Nguyen, [On a conjecture of Gluck](https://www.renyi.hu/~maroti/largest-character-degree7.pdf), arXiv:1402.0366v2, Section 7 proofs of Theorems 4 and 8, and Gluck [1985](https://doi.org/10.4153/CJM-1985-026-8), Lemma 1.5. We use precisely these established group-structure results, not any unproved strengthened Gluck conjecture. The latter paper's global maximum-character-degree bound is weaker for the average-moment argument. These are standard finite group theory, including a classification-dependent theorem.
* [OpenAI, The matrix multiplication exponent is nine fourths, 24 November 2026](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), exact square asymptotic rank and lower bound in their formal model. This recent mathematical input is named as conditional. Its square asymptotic-rank theorem, combined with asymptotic spectral duality, gives the full semisimple group algebra lower in Section 3; no assumption of actual direct-sum additivity of finite tensor rank.

Current 28 December 2026 pre- and post-proof arXiv/GitHub/2025–26 direct primary searches for rectangular TPP barriers, finite-group full convolution work, Plancherel-average character degrees, and abelian-subgroup-index obstructions did not locate an equal-scope character-moment or critical full-convolution lower. This is a bounded prior gate, not an absolute precedence assertion.

## 1. Plancherel entropy controls maximum character degree, subgroups, and abelian index

For any finite group H, write b(H)=max dimension of an irreducible complex representation, and let mu_H(chi)=chi(1)^2/|H| be the Plancherel probability. Define
```
h(H)=sum_chi mu_H(chi) log chi(1).
```
All logarithms natural.

**Universal maximum-degree inequality.** Let pi be an irreducible of dimension b(H). Sample rho according to mu_H; conditioned on rho, sample an irreducible constituent sigma of pi tensor rho with probability
```
Pr(sigma|rho)= mult(sigma,pi tensor rho) d_sigma/(b(H) d_rho).
```
The conditional probabilities sum to one by dimension. The second marginal is again mu_H: the multiplicity sum sum_rho d_rho mult(sigma,pi tensor rho) is b(H)d_sigma, because pi tensor the regular representation is isomorphic to b(H) copies of the regular representation (characters agree at all elements). If this conditional probability is positive, pi is a constituent of sigma tensor rho^* by the character inner product (tensor-Hom reciprocity), so d_rho d_sigma>=b(H). Log and expectation over the two identical marginals give
```
2 h(H) >= log b(H).                                                (3)
```
This controls the **entire Plancherel mean** in terms of the maximum, not merely the one largest summand with potentially tiny probability. In particular for every alpha>0,
```
E_mu d^alpha >= exp(alpha h(H)) >= b(H)^(alpha/2)
```
by Jensen. The coupling requires no assumption that H is solvable or that all its degrees are close.

**Restriction monotonicity.** For any subgroup J<=H, sample rho~mu_H and then a constituent tau of its restriction to J with probability mult(tau,rho|_J)d_tau/d_rho. The second marginal is exactly mu_J because restriction of the regular H-representation is [H:J] copies of the regular J-representation. Since every surviving d_tau<=d_rho, this shows h(J)<=h(H). No assumption that J is normal.

**Abelian index inequality.** Let F=F(G) be the Fitting subgroup, a finite nilpotent group. The expected value of d^-2 under mu_G is the commuting probability cp(G)=number of conjugacy classes divided by |G|. Jensen for exp yields cp(G)>=exp(-2h(G)). Guralnick–Robinson gives cp(G)<=|G:F|^-1/2. Hence
```
|G:F|<=exp(4 h(G)).
```
The Isaacs–Passman theorem gives an abelian subgroup J of F of index <=b(F)^4. By (3) and restriction monotonicity,
```
|F:J|<=exp(8h(F))<=exp(8h(G)).
```
Therefore the complete, unconditional estimate for some abelian J<=G is
```
[G:J]<=exp(12 h(G)).                                              (4)
```
For nilpotent G, F=G, the factor exp(4h) is unnecessary and one has exp(8h(G)). This is an average-degree control, not a max-degree condition on a group selected in advance.

## 2. Arbitrary single TPP subsets and the full moment lower

The TPP convention is: for A,B,C subsets, if a'a^-1 b'b^-1 c'c^-1=1, with pairs from their respective subsets, each pair agrees. In particular pair encodings such as A^-1 B are injective, so g>=D. For example a^-1 b=a'^-1 b' implies a'a^-1=b'b^-1, so a'a^-1 b b'^-1=1 and choose the third quotient identity. The same holds for any pair by putting the other quotient identity.

Let J be an abelian subgroup of index m. Choose for each of A,B,C a right coset Jx on which it has maximum intersection, at least a/m,b/m,c/m by pigeonhole. Translate each selected piece on the right by x^-1 for its own coset. All quotients a'a^-1, and similarly for the other sets, are unchanged. The translated pieces are subsets of the abelian J satisfying TPP, so their triple multiplication map into J is injective: an equality of two products rearranges into the TPP equation by commutativity. Their size product is at least V/m³ and at most |J|=g/m. Thus
```
V <= g m² <= g exp(24 h(G)).                                     (5)
```
For nilpotent G use exp(16h(G)) instead. If G is abelian take m=1, giving V<=g directly.

Because E_mu d^alpha >= exp(alpha h(G)) and is at least one, (5) gives
```
sum_i d_i^(2+alpha) = g E_mu d^alpha
                    >= g max(1,(V/g)^(alpha/24)).
```
For the last inference of (1) when 0<alpha<=24, observe that g>=D and g^(1-alpha/24)V^(alpha/24) is increasing in g. For alpha>24 that monotonicity reverses; the cap at one in (1) follows by replacing alpha by 24 in the bound (since d_i>=1). Precisely, the universal first bound holds for every alpha>0, while the D k^(alpha/24) corollary is asserted for 0<alpha<=24, and when alpha>24 one obtains D k. For nilpotent groups the analogous threshold is 16. The applications use alpha=1/4, comfortably within the required range. For g>=V the g bound alone is enough. Thus no hidden limiting large-size assumption, and the relevant constant is exactly one.

## 3. From character costs to full convolution complexity (conditional)

Write M_n for the ordinary square matrix multiplication tensor. The named recent theorem states that its asymptotic rank over C is n^(9/4). By the ordinary asymptotic spectral theorem of Strassen there exists an asymptotic spectral point phi with phi(M_2)=2^(9/4). This same single phi gives phi(M_n)=n^(9/4) for all integers n>=1: compare n^h with consecutive powers of 2 and use padding/restriction monotonicity, multiplicativity, then take h-th roots. The upper and lower inequalities converge to the same value.

Wedderburn gives the algebra isomorphism C[G] ~= direct product over i of Mat_(d_i)(C), hence the full multiplication tensor is linearly equivalent to the direct sum of those square multiplication tensors (outputs may be dualized in the usual trilinear convention). Spectral points are additive on direct sums. Consequently
```
asymptotic rank(C[G]) >= phi(C[G]) = sum_i d_i^(9/4).
```
In fact equality also follows by subadditivity of asymptotic rank and each square value, but only the displayed lower is used. This is not a claim that finite tensor rank is additive.

Geometric border rank is at least asymptotic rank by the standard tensor-power/interpolation argument (the cited 2026 Corollary on rank at each size recalls it). Exact rank is likewise no smaller. Apply (1) with alpha=1/4. The result is a lower bound for the full group multiplication **independent of how it is implemented**.

For the arithmetic version, use the following standard bilinearization. A formal scalar circuit with +/-/times/divide computing a bilinear map is expanded at a generic base point where denominators are nonzero. In increments z times the first bank and w times the second, keep coefficients of 1,z,w,zw. Every multiplication has the two new mixed products u_z v_w+u_w v_z, with other mixed propagation linear in previous zw coefficients. If y=u/v then
```
y_zw=(u_zw-y_0 v_zw-y_z v_w-y_w v_z)/v_0,
```
again at most two new products of linear forms. The coefficients y_z,v_z depend only on the first bank, likewise w on the second. Bilinear output's zw coefficient is the original target regardless of base. Thus each nonscalar multiplication/division contributes at most two bilinear rank-one products; linear operations/constant scaling contribute none. This is also the named 2026 theorem's standard bilinearization argument. It proves work >= R/2 for full multiplication.

Complex (or characteristic-zero by extension to an algebraically closed characteristic-zero field with the same square result) full convolution scope is sufficient to lower-bound any universal ring algorithm implementing this construction. We do not infer a lower bound for modular group algebras when the field characteristic divides g.

## 4. Why this is a critical-width barrier, and precise exclusion of broader methods

For a=c=N and b=floor(sqrt N), D=N², k=b. (2) yields N² b^(1/96), i.e. polynomial overhead N^(1/192) in rank/work, rather than the desired N^(2+o(1)) group-convolution work, assuming the cited square input. More generally for a>=b>=c it has D=ab and factor c^(1/96): this route misses the whole flat rectangular near-quadratic/near-largest-leg region when all three dimensions are powers with positive exponents.

For an ordinary coordinate-box panel compiler assume each call covers an actual box of dimensions (a_j,b_j,c_j) within the N by K by N triple index grid, and uses one arbitrary-input full group convolution and a TPP realization for that box. Assume every elementary triple is covered, as is necessary when the results are linear combinations of computed coordinate-box contributions only. Let V_j=a_j b_j c_j and k_j=min(a_j,b_j,c_j). Then sum V_j>=N²K and k_j<=K. Since alpha/24=1/96<1,
```
sum cost_j >= (1/2) sum V_j k_j^(1/96-1)
           >= (1/2) K^(1/96-1) sum V_j
           >= (1/2) N² K^(1/96).
```
This adds no disjointness requirement and allows unequal and overlapping boxes. It does NOT cover arbitrary oblique linear re-encodings, overlapping compressed contractions, STPP with an independent product family in one convolution, or algorithms that only compute the specific coefficients needed for the restricted input family instead of invoking full multiplication. The latter can be much cheaper than the arbitrary group-algebra bilinear map; no inference is made for them. The 2025 infinite-group separation method and ordinary polynomial degeneration are different approaches and intentionally outside this theorem.

## Reproduction

The exact verifier constructs real integer character tables for small groups, literal finite group multiplication tables, and tensor-product multiplicities by character inner products. It computes the Plancherel coupling and restriction marginals as rational probabilities, checks the degree-product guard of every nonzero constituent, and tests the resulting entropy inequalities in integer powers (no floating logarithms). It exhausts small normalized TPP triples, checks coset selection and injective abelian products, and checks literal convolution outputs for selected triples. It also checks the exponent/box-cover accounting with exact rational/integer power comparisons. The group structure theorems and spectral premise are mathematical inputs, not inferred from examples. Exact finite checks support but do not replace the proof. Execute bash replay.sh with Python 3.
