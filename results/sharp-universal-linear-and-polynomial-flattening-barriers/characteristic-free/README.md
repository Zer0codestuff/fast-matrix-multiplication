# Characteristic-free all-order linear rank-method barrier, including actual small finite fields

28 December 2026. **Theorem (all fields, all orders, all aspect ratios).** A linear matrix flattening L may have arbitrarily large finite output dimensions. Put d>=2, local dimensions n_i>=2, w_i=n_i-1, and W_S=product_(i in S) w_i (W_empty=1). Let rho_geo be the maximum rank of L on pure tensors over the algebraic closure, and R_geo the maximum rank on all tensors over that closure. Then
```
R_geo/rho_geo <= 1 + (1/2) sum_(S subset [d]) min(W_S,W_(S^c)).      (A)
```
For a fixed finite field F_q, define rho_pt and R_pt by maximizing only over that field's actual pure and all tensors. Put t=q/(q-1). For ANY downward-closed family F of nonempty subsets of [d] (downward closed among nonempty subsets), containing at least one of S,S^c for every nonempty proper S,
```
R_pt/rho_pt <= 2 t^d + sum_(S in F) W_S t^(d-|S|).                   (B)
```
One may choose F by taking the less expensive member of each complementary pair with weights W_S, including a consistent tie resolution. If every w_i/t>=1, one can instead optimize using weights W_S t^(-|S|) in the same manner. These bounds hold without any restriction on characteristic, q, or the sizes of the output matrices. For d=3 in geometric scope (A) implies R_geo/rho_geo <= a+b+c-1, hence every sequence of ordinary border substitutions on arbitrary modes followed by any linear flattening certificate has the same ceiling. This is asymptotically attained for equal sides in any algebraically closed characteristic, and the leading geometric rectangular potency equals min(bc,a+b)(1+o(1)) whenever a>=b>=c->infinity and c=o(a+b). For fixed q and d, (B) gives O_(d,q)(n^floor(d/2)) for the actual finite-field rank method, including F2, not merely a geometric or large-field bound. State (B) for tensor rank, not ordinary geometric border rank with a pointwise-only cap.

This is a method barrier and **not** a bound on the actual tensor rank or a new ordinary MM exponent. No nonlinear rank-method, Boolean circuit, numerical, or hardware claim. The proof is independent of complex norm moments. For complex uniform dimensions the sharper 2026 Lovitz bound for d=3 and the independently established all-order complex sharp results are separately credited, not subsumed by (A).

## 0. Strongest equal-scope prior

* Efremenko, Garg, Oliveira, Wigderson, [arXiv:1710.09502](https://arxiv.org/html/1710.09502), Theorems 1.1 and 4.4: symbolic rank methods imply a uniform 2^d n^floor(d/2) bound. Their introduction footnote 7 explicitly requires fields large enough in the matrix output dimensions; those dimensions may be exponentially large. Their numerical-to-symbolic formal matrix expansion is foundational and credited.
* Garg, Makam, Oliveira, Wigderson, [arXiv:1904.04299](https://arxiv.org/html/1904.04299), Corollary 8.5 gives, for uniform n=k+1, the bound 2 sum_(j<=m) binom(d,j) k^j when d=2m+1; for even d=2m it gives 2 sum_(j<m) binom(d,j) k^j+binom(d,m)k^m. Formula (A) is precisely one half of these expressions plus 1. In degree three this improves the old 6n-4 to 3n-1 in all algebraically closed characteristics.
* J. Buczynski, February 2026, [Cactus barriers](https://arxiv.org/html/2602.11309v1), Theorem 1.3, works in all algebraically closed characteristics, recovering in particular the rectangular Segre cactus ceiling 2(a+b+c-2). Our proof does not claim a smaller cactus rank bound: it is a linear-matrix-method-specific shared row/column charge.
* B. Lovitz, October 2026, [arXiv:2610.08504v1](https://arxiv.org/html/2610.08504v1), complex order-three sharp leading 2n and explicit 3n-o(n) border rank via substitution and Koszul. Mesawi, December 17 2026, [Barriers for Linear and Kronecker-Koszul Flattenings of 3-Tensors](https://www.alphaxiv.org/abs/2612.linear-kronecker-koszul-flattenings), complex rectangular and multi-mode results. The separate [complex rectangular potency theorem](../rectangular-three-factor/README.md) has stronger bounds, and the [higher-order complex moment theorem](../uniform-any-order/README.md) is stronger in balanced formats. This article addresses arbitrary characteristic and finite-field pointwise scope. No claim to improve their complex balanced bounds.

Pre- and post-derivation arXiv/GitHub/2025-26 searches on geometric and fixed-small-field matrix rank method potency, finite-field barriers, and Schur complements surfaced no equal-scope result. In particular the 2018 and 2019 general-order large-field results and the February 2026 any-characteristic cactus result were opened directly. This is a bounded prior gate rather than a priority guarantee.

## 1. Algebraic paired tangent-rank charge (no characteristic assumption)

Work over an infinite algebraically closed field K; a transcendental extension is harmless because matrix ranks and polynomial identities extend. Write
M(x_1,...,x_d)=L(x_1 tensor ... tensor x_d).
Choose a pure base point p=(p_1,...,p_d) at generic rank rho=rho_geo. Choose a basis (p_i,e_i1,...,e_i,w_i) for every leg. By constant invertible row and column transformations normalize M(p) to the block matrix diag(I_rho,0), allowing rectangular outer dimensions. Write each M in four blocks A,B,C,D with A upper-left rho by rho. On a symbolic multiaffine chart x_i=p_i+t_i v_i, A has invertible constant term while B,C,D have zero constant term. Since rank M<=rho symbolically,
```
D = C A^(-1) B                                                     (1)
```
as a formal power series in the t_i over K. This follows by the Schur-complement row/column operations, not ordinary differentiation, and applies in every characteristic. Let M_S(v_S) mean the coefficient of product_(i in S)t_i: it is precisely L of a pure tensor with v_i in legs S and p_i elsewhere; A_S,B_S,C_S,D_S are its blocks. When S is empty use the base matrix. For each nonempty S, (1) expresses D_S as a sum of products C_U Z V_B, where U and V are disjoint nonempty subsets of S, Z is an appropriate coefficient of the formal inverse A^(-1), and V_B denotes B_V. No integer factorials are divided. In particular, if |S|>=1, both U,V are proper subsets of S.

Let F be any family in (B). Order all pairs (S,alpha), where S in F and alpha is a choice of one nonbase basis coordinate on each leg in S, by increasing |S| (arbitrary ties). Build two subspaces RCOL and SROW of the lower row space and right column dual space, respectively, starting at zero. At each pair append all columns of C_S(e_alpha) to RCOL and all rows of B_S(e_alpha) to SROW. We will charge the joint increase in these two dimensions just once for that pair.

Indeed, when processing S, all nonempty proper subsets that appear in (1) belong to F and have already been processed in all basis coordinate choices. By (1), the induced lower-right block after quotienting the lower row space by RCOL and restricting the right column space to ker SROW vanishes. The projected coefficient matrix thus has form
```
[ A_S  Bbar_S ]
[ Cbar_S   0  ] .
```
Its rank is at least rank Cbar_S+rank Bbar_S: restrict to right columns (image rank Bbar_S in the top block) and then project to bottom rows (image rank Cbar_S from left columns). Projection/restriction cannot increase rank. The two ranks are exactly the newly appended column and row dimensions. The coefficient matrix M_S is a literal pure image. The increase is therefore at most rank M_S, at most rho. This holds even when earlier same-order coefficients are included among the already charged spans. It does NOT charge two separate copies of rho.

After all selected coefficients, write r_col=dim RCOL and r_row=dim SROW. For ANY coefficient M_T of the full tensor basis (now T ranges over every subset), every (1) product contributing to D_T has disjoint nonempty U,V. At least one of these belongs to F: if U,V both outside, V subset U^c and downward closure forces U^c outside, contradicting the complement cover. Thus every D_T vanishes under the final two quotients. The same holds for any linear combination, hence any tensor input X. The original matrix L(X) maps the subspace of right columns ker SROW into the top rho rows plus RCOL, and all other columns have complementary dimension at most rho+r_row. It follows that
```
rank L(X) <= 2 rho + r_col + r_row
          <= 2 rho + sum_(S in F) sum_alpha rank M_S(e_alpha).
                                                                    (2)
```
This is the weighted paired rank-cover inequality, including arbitrary output dimensions. There are exactly W_S basis choices alpha. In geometric scope it gives R_geo/rho<=2+sum_(S in F)W_S.

## 2. Optimal complement family for this cover argument

For w_i>=1, perturb the positive weights by arbitrarily small factors >1 so all subset products are distinct apart from the trivial empty case (in particular no complementary tie remains). Take nonempty S whenever its perturbed product is smaller than the complement's. The family is a downset among nonempty subsets because removing an index decreases that product and increases the complement. It selects exactly one of each complementary pair other than empty/full, with the smaller original product (ties resolved arbitrarily by sufficiently small perturbation). Its total original weight is half the sum of all complementary minima minus 1. By (2) this gives (A). For uniform n=k+1 its right side is
```
1+sum_(j<=m) binom(d,j) k^j,                   d=2m+1
1+sum_(j<m) binom(d,j) k^j + (1/2) binom(d,m) k^m, d=2m.
```
The additive 1 is real proof slack, not silently dropped in finite dimensions. One-dimensional legs are removed harmlessly. For d=3 the downset of all singletons gives 2+(a-1)+(b-1)+(c-1)=a+b+c-1, and the exact complementary minimum may be smaller for extreme aspect ratio.

## 3. Pointwise finite fields: multiplicities instead of large-field evaluation

We give the rank specialization estimate explicitly. Let A(x) be a matrix each of whose entries is affine linear in a block of m variables over any extension of F_q. Let R be its symbolic rank. Choose a nonzero R by R determinant f(x) of total degree<=R. At any a in F_q^m, the vanishing multiplicity of f at a is at least R-rank A(a): constant row elimination on the minor creates at least that many entire zero rows at a, each from polynomials in the maximal ideal at a. Thus each term of its determinant has the required order, even when the point or matrix is singular.

For completeness, a nonzero polynomial f of total degree D over any extension of F_q has average vanishing multiplicity over F_q^m at most D/q. Prove this by induction on m. Write f(x',x_m) with leading x_m coefficient g(x') nonzero, x_m degree h; degree(g)<=D-h. At a' choose a Hasse derivative of g in x' of order s=mult(g,a') that is nonzero at a'. Apply that same derivative to f and specialize x' at a'. The resulting univariate polynomial in x_m is nonzero degree h. For each a_m, mult(f,(a',a_m))<=s+mult(the univariate polynomial,a_m): a nonzero coefficient at order s plus the univariate order is a nonzero mixed Taylor coefficient of f. Summing over a_m gives <=q s+h. Sum over a' and apply induction. For m=1 this is the usual polynomial root multiplicity sum. This proof includes all small characteristics, using coefficient extraction, not divided derivatives.

Consequently
```
average_(a in F_q^m) rank A(a) >= (1-1/q) R.                       (3)
```
When the original map is multilinear in d independent vector blocks, one can specialize any one block while retaining all other unspecialized variables as a rational function field in (3). There exists an actual F_q assignment with symbolic rank at least (1-1/q) times the previous value. Repeat for h blocks to obtain a factor at least (1-1/q)^h. In particular, for a matrix obtained by fixing all but h of the pure input blocks to F_q coordinates, its generic rank is at most t^h rho_pt.

Now choose p truly generic over a transcendental extension for the block proof. For each leg the complement basis e_ij can be chosen from the ordinary F_q coordinate vectors: omit any one coordinate where p_i is nonzero. The coefficient matrix M_S in (2) has exactly |S| actual coordinate vector legs, while the other d-|S| are generic. Invertible output normalization at p preserves rank, so its rank is at most t^(d-|S|) rho_pt by (3). Likewise rho_geo<=t^d rho_pt. Substitution in (2) proves (B) even for q=2. The same argument applies to each member of F with a potentially smaller actual symbolic rank; inequality (B) uses only the universal maximum.

For uniform n, choose F as in section 2. Its subsets have size<=floor(d/2), so for fixed d and q (B) is O_(d,q)(n^floor(d/2)) with an explicit constant. If all w_i/t>=1, the complement optimization can instead be carried out with weights w_i/t, exactly as in section 2; if some are smaller than one, just use the geometric family (no false monotonicity). There is no field-size or output-size bound here. This is genuinely pointwise finite rank, distinct from evaluating the same geometric rank cap over a larger field.

## 4. Geometric consequences: standard substitution and rectangular leading

For a three-factor geometric tensor on local dimensions (a,b,c), the standard border substitution method charges at most one unit per deleted local dimension, possibly choosing a restriction based on the unknown degeneration. A legal certificate obtained by any such sequence proves an additive amount at most (a-a')+(b-b')+(c-c') plus a linear-flattening integer lower bound on the final positive dimensions (a',b',c'). Formula (A), or the trivial matrix case if a leg falls to dimension 1, bounds that integer by a'+b'+c'-1. The total is at most a+b+c-1. No claim about methods that introduce new tensor factors, employ nonlinear flattenings, or compute other ranks.

This leading 3n is asymptotically achievable in every algebraically closed characteristic by Lovitz's construction and proof (credited; not a new construction). Replace its scalar 2 by a nonzero lambda whose powers through max(me,e²) are distinct. Such lambda exists over any algebraically closed field: over an algebraic closure of a prime field take a root of unity of order coprime to p and larger than that finite bound. In Lovitz Lemmas 3.1-3.4, the distinct Vandermonde vectors remain independent; the nonzero determinant of the leading-degree Koszul matrix is detected by formal t->infinity, no real topology needed; and the total nullity at distinct evaluation nodes is bounded by the polynomial determinant degree over any field. The multiaffine block shift support, greedy prefix pigeonhole, and geometric substitution are unchanged. Hence the same 3n-11n^(3/4) certificate exists in any algebraically closed characteristic. Not asserting integer coefficient bit complexity in positive characteristic or attainment over each fixed small finite field.

For a>=b>=c>=2, trivial all-tensor rank<=bc bounds potency in every field and attains bc when a>=bc (ordinary flattening). For a<bc use the Vandermonde tile lower already proved and credited in the independent rectangular complex result: a0=floor(a/g), b0=floor(b/g), h=a0+b0-1<=c, with g=min(b,ceil((a+b)/c)); disjoint a0-by-b0 blocks sharing exterior h-dimensional coordinate space. Any a0 and b0 subset of Vandermonde vectors is independent over a sufficiently large extension; the literal wedge kernel argument has signs +/-1, also valid in characteristic two. The pure cap is binom(h-1,a0-1); each tile Koszul matrix is invertible of dimension a0 binom(h,a0), or equivalently b0 binom(h,a0-1), giving potency h per tile. Thus g h >=(1-5/c)min(bc,a+b), for c growing. If c=o(a+b), (A) supplies upper min(bc,a+b+c-1)=(1+o(1))min(bc,a+b). This includes highly rectangular critical thin matrix multiplication leg dimensions (N²,N floor(sqrt N),N floor(sqrt N)), where geometric standard substitution plus linear certificates cannot exceed N²+O(N^(3/2)) in any characteristic. Asymptotic optimality of the general-order geometric (A) when sorted aspect ratios are all comparable is NOT claimed.

## Reproduction

The verifier uses exact modular linear algebra, actual multiaffine coefficient families of pure rank bounded by a known base rank, including mixed exterior/matrix product blocks and random row/column basis changes. It checks every paired rank-charge and complete cover on these families in small characteristics. It checks exact weighted complement downsets, all complement/union constraints, geometric even/odd coefficient formulas, and finite-field polynomial Hasse multiplicity and rank-specialization examples. The mathematical proof, not finite examples, establishes the general result. Run python3 -B verify.py and compare to verified.json (or bash replay.sh).
