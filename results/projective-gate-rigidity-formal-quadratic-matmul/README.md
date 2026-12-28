# Projective gate rigidity at the matrix multiplication exponent
28 December 2026. **Independent exact algebraic result, conditional only as specified below.**

Let R = n^omega_F denote the true asymptotic rank of square matrix multiplication over F. The following results use Strassen spectral duality and, for full formal circuits and quadratic algorithms, Li 2611.04175v1 Theorem 2.1 (semidirect untwisting). Numerically inserting the November 24, 2026 all-field exponent claim gives omega_F=9/4. The structural statements in terms of actual omega do not require that numerical claim. No pointwise Boolean, nondeterministic verification, finite precision, new exponent or hardware claim.

**Theorem A (arbitrary formal rational circuits, near-optimal nonlinear count).** Let M count nonscalar multiplication/division and A count binary addition/subtraction in a circuit for formal n-by-n MM. At a generic regular point, each nonlinear gate supplies a symmetric rank-at-most-two full mixed Hessian source. If M=(1+o(1))R, then after deleting o(M) such gates, their two-dimensional derivative spaces are pairwise disjoint (intersection zero), and each of the retained gates has three pairwise nonproportional nonzero actual forward derivatives, namely its two operands and its result. Thus
```
A >= (2-o(1))R - 2n^2,
A+M >= (3-o(1))R - 2n^2.
```
More precisely let theta=omega_F/3, lambda0=2^theta, K=2lambda0/(2lambda0-3). Then M>=R and
```
A >= 2M - 3K(M-R) - 2n^2.                         (1)
```
This also yields a strictly stronger joint all-rank leading constant when combined with the earlier formal logarithmic Hessian bound (see Section 2). The key result is the structural rigidity for arbitrary circuits, not only a small adjustment to a leading constant.

**Theorem B (separated quadratic algorithms).** A quadratic algorithm first forms arbitrary homogeneous linear forms of the combined two input banks, computes r active products of two such forms, then applies a linear decoder to the r products. Scalar multiplication is free; binary additions in the linear stages count. If r=(1+o(1))R, all but o(r) operand slots have pairwise distinct projective linear forms, and all but o(r) output coefficient slots are pairwise projectively distinct. Total addition and nonscalar count is at least (5-o(1))R-4n^2. The same applies to standard separated bilinear algorithms. Conditional on omega_F=9/4, for arbitrary r the separated quadratic model needs
```
A >= (8/6^(3/4))R - 4n^2,
A+r >= (8/3^(3/4))R - 4n^2.
```
The separated bilinear model has stronger arbitrary-r bounds
```
A >= (4/sqrt(3))R - 4n^2,
A+r >= (13/5^(3/4))R - 4n^2.                      (2)
```
All formulas also hold for batches of independent square products with R replaced by sum_j n_j^omega_F and n^2 by sum_j n_j^2, even if a single circuit mixes their gates. Section 5 gives the precise border linear-stage extension. The upper algorithm at these leading constants is unknown and not asserted.

## 0. Direct prior and scope
* [The matrix multiplication exponent is nine fourths (Nov 24 2026)](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), Corollary 1.2: half R nonlinear lower (with numerical exponent). [Li, Semidirect sums of tensors and the matrix multiplication exponent, 2611.04175v1](https://arxiv.org/html/2611.04175v1), Theorem 2.1: asymptotic untwisting, including different maps on the shared mode. Li Introduction states the border-rank-q+1 construction for Str_q. We use the elementary larger fact that every 3-by-3-by-2 pencil has geometric border rank at most three; see proof.
* Companion published result for arbitrary formal circuits at owner repo commit [6102b670](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/6102b670): full Hessian and normalized log mixed jet bounds M>=R, A>=2^(omega/3)R-3n^2. Its core equations are rederived below for completeness. The new result is disjoint derivative-plane rigidity, together with encoder/decoder projective multiplicity laws and substantially stronger leading bounds in the stated stage model.
* Classical transposition/additive duality [Winograd, On the Additive Complexity of Matrix Multiplication, 1975](https://doi.org/10.1137/0205016); [Kirkpatrick-Kedem, Addition Requirements for Rational Functions, 1977](https://doi.org/10.1137/0206015) unrestricted additive quadratic-scale lower (square 2n^2-3n+1; 1975 Cornell report https://hdl.handle.net/1813/7322). [On the Reuse of Additions in Matrix Multiplication, 1995](https://doi.org/10.1137/S0097539793251761) studies reuse restrictions. [Raz 2002](https://doi.org/10.1137/S0097539702402147) bounded-coefficient total work. Direct current 2025-26 arXiv/GitHub searches for distinct linear operand forms, rank-scale repeated directions, arbitrary quadratic addition lower, and encoder complexity surfaced rank-size and fixed-scheme work, e.g. [55 additions for rank-23](https://arxiv.org/abs/2607.28676), not the present near-optimal rigidity or universal leading stage count. The elementary graph transposition and matrix-pencil claims are classical; novelty is their joint spectral consequences.
* [Alman-Li, Asymptotic Rank Speedup Theorems, Revisited, CCC26, 2605.21738v1](https://arxiv.org/html/2605.21738v1), Corollary 6.1 and Theorem 6.3 concern strict gap between nonminimal border rank and asymptotic rank. No claim to originate such a gap. Our proof uses grouping within actual proposed circuits, not a generic finite-rank gap.

## 1. Full mixed gate tensor and its local plane decomposition
Choose a regular generic basepoint for all nonzero rational intermediate values over a finite extension E of F if needed. Remove identically zero rational wires, or count their zero sources as bad gates. Substitute independent full direction banks u,v into x=x0+e u+f v in the square-zero ring e^2=f^2=0. For every scalar gate z write its base z0, linear coefficient ell_z in either direction, and full mixed coefficient H_z(u,v). Additive and scalar-linear operations only propagate old H. Product z=ab contributes the fresh matrix ell_a otimes ell_b + ell_b otimes ell_a, in addition to a0 H_b+b0 H_a. For z=a/b, the identity a=zb shows
```
H_z = (H_a-z0 H_b-ell_z otimes ell_b-ell_b otimes ell_z)/b0.
```
Thus the full mixed output tensor S is a sum over the M nonscalar gates of symmetric matrices B_g of rank <=2 tensored with output vectors w_g. Earlier sources propagate by scalar linear coefficients. These identities are literal in characteristic two. For a bilinear target T(A,B), S=T(A1,B2)+T(A2,B1), exactly a semidirect sum of T and its input swap on disjoint first/second banks and shared output. Square MM is isomorphic to its swap by transposes, including on the common output. Li Theorem 2.1 yields S >=_asym D_2 otimes T, where D_2 is the matrix identity of size two between the two derivative sites (third factor scalar).

For any spectral point phi maximizing T_2, phi(T_n)=n^omega_F for every n by tensor powers and padding to dyadic powers. For a batch the same point gives phi(T)=R by additivity; the componentwise swap is still an isomorphism. The sum of the three EPR exponents of this point is omega_F, since their product is the square tensor M_2. Permute the sites of the spectral point (which still maximizes every square) so that its first-two EPR exponent theta_b is maximum, theta_b>=theta=omega_F/3. Set lambda=2^theta_b>=lambda0>=2^(2/3)>3/2. Then
```
phi(S)>=lambda R,  phi(B_g otimes w_g)<=lambda.
```
In particular M>=R. Field invariance of the actual square exponent under finite extension follows by expanding the coefficients of each rank decomposition in an E/F basis and projecting to F after each tensor power: overhead <=[E:F]^2 independent of the power.

## 2. Pairwise intersection forbids near-optimal mixed sources
For a rank-two symmetric source matrix its column and row spaces agree, a plane P_g in the full derivative dual space. Any two such planes which intersect nontrivially have sum dimension <=3. The sum of the corresponding two sources thus belongs, after linear maps, to a 3-by-3-by-2 tensor. **Every such tensor has geometric border rank <=3:** over the algebraic closure, a Zariski-open dense set of pairs of 3-by-3 matrices (D,E) has D invertible and D^{-1}E three distinct eigenvalues (the condition is nonempty in every characteristic, using diagonal distinct eigenvalues). Left/right basis changes give (I,diagonal), a sum of three pure tensors. The geometric rank-three secant closure contains the whole affine pair space. Hence its spectral value over any base field is at most three, by the usual border-rank-to-asymptotic-rank implication (finite extension coefficient descent and interpolation). This also covers coincident planes and smaller output span.

Mark l rank<=1 or zero-output sources (individual phi<=1). From the remaining rank-two nonzero sources choose a maximal disjoint pairing of planes with nonzero intersection; let k be its number of pairs. Pair contributions each cost <=3 instead of 2lambda; all unpaired nonbad planes are pairwise intersection-free. Subadditivity gives
```
lambda R <= lambda M - (lambda-1)l - (2lambda-3)k.   (3)
```
Consequently l+2k <= max(lambda/(lambda-1),2lambda/(2lambda-3))(M-R) <= K(M-R). For a retained product, its two operand derivatives are independent, else B_g has rank <=1. Their values a0,b0 are nonzero and ell_z=b0 ell_a+a0 ell_b, so the two operand lines and result line are three distinct nonzero lines in P_g. At a division the pair ell_z,ell_b is independent and ell_a=b0 ell_z+z0 ell_b, giving the same three actual lines. The generic nonzero choice includes all nonzero gate values. Distinct retained planes have zero intersection, so all these 3(M-l-2k) lines are distinct. All forward derivative lines of the actual tape number <=d+A+M (d raw inputs; each counted gate produces at most one new projective derivative line; scalar multiplicative wires preserve it; constant/zero wires add none). This proves (1), with d=2n^2 or 2sum n_j^2.

For comparison, the normalized mixed coefficient K_z=H_z/z0-(ell_z/z0) otimes (ell_z/z0) makes product/division a pure sum/difference and each addition a single fresh rank-one source (Section 1 of the published logarithmic proof). One raw rank-one debit per input and one per output gives A >= lambda0 R-d-m. Combining this with (1), d=2n^2,m=n^2, yields
```
A+M >= [1+lambda0+(2-lambda0)/(3K-2)]R - 3n^2.
```
Indeed minimize over x=M/R>=1 the maximum of x+lambda0 and 3x-3K(x-1), attaining their intersection. The important strengthening is the rank-rigidity regime of (1). We do not infer 5R for arbitrary interleaved nonlinear circuits.

## 3. Multiplicity and work in separated bilinear algorithms
For a bilinear rank decomposition T=sum_g u_g otimes v_g otimes w_g of r nonzero terms, group equal projective lines independently in each coefficient bank. For one bank with distinct count s and group sizes m_i>=1, sum m_i=r, each group's contribution is a one-slice matrix tensor of rank <=m_i. Choose a square-maximizing point with minimum opposite-wire exponent, <=theta, by mode permutation. Therefore for each of the three group lists,
```
R <= sum_i m_i^theta,
s >= (R/r^theta)^(1/(1-theta)),
r-s <= (r-R)/(2-2^theta).                         (4)
```
Here theta<1 by the classical rank-seven algorithm. Jensen gives the second inequality; the third follows from m^theta <=1+(m-1)(2^theta-1) for integer m>=1, by concavity. Every repeated group contains at most twice its number m-1 of extra terms, so near-optimal r/R the fraction of terms with repeated lines is o(1).

Let d1,d2,d3 be the raw input and output dimensions. A binary linear preprocessing circuit, even if it mixes the banks internally, has at least s_U+s_V-d1-d2 additions, since raw projective directions and one new direction per addition are the only sources of distinct homogeneous forms (scalar multiplications are free). For the decoder W: F^r -> F^{d3}, discard dead nodes; every raw product input is used since its coefficient vector is nonzero. Collapse scalar wires into edge weights; a linear binary addition circuit with c additions has 2c incoming operand edges and d3 terminal output edges (count multiplicity). Each surviving vertex has at least one outgoing operand or output edge. Transposing this literal DAG, the adjoint at each such vertex is the sum of its weighted outgoing contributions. The transposed circuit costs at most (2c+d3)-(r+c)=c+d3-r additions; it computes the r linear forms W^T whose s_W projective lines are distinct. Thus c+d3-r>=s_W-d3, so c>=s_W+r-2d3. Homogeneous projection permits affine constants or additive raw-linear terms to be omitted without increasing additions if such terms were supplied to the stages. Hence
```
A >= r+s_U+s_V+s_W - (d1+d2+2d3),
A+r >= 2r+s_U+s_V+s_W - (d1+d2+2d3).              (5)
```
For square or batches the debit is 4 sum n_j^2. Near r/R=1 all three s/r tend to 1 by (4), proving the stated 5R. More explicitly for any a>=0 distribute a*r over the three group lists, obtaining
```
a*r + s_U+s_V+s_W >= R min_{m integer >=1} (a*m+3)/m^theta.
```
At theta=3/4, for a=1 the continuous minimizer is m=9 (value 4/sqrt(3)); for a=2 it is m=4.5, and comparison of fourth powers at m=4,5 selects m=5 (value 13/5^(3/4)). This proves (2). The rank count is the actual number of active products, not a hypothetical minimum of tensor rank.

## 4. Quadratic algorithms: mixed encoders and stronger near-optimal count
Suppose each of the r active products is any product of two linear forms of the combined raw inputs, and a linear decoder outputs T. Apply the full mixed Hessian at a generic basepoint to this stage model. Each source plane is the span of the two operand forms, with rank<=1 if proportional (zero source in characteristic two). The matching argument of Section 2 implies that at least r-K(r-R) product slots have rank-two source planes pairwise disjoint; their two distinct operand lines are all different across slots. Thus the number s_in of distinct nonzero projective operand forms obeys
```
s_in >= 2r-2K(r-R).
```
All but o(r) operand slots are unique in the near-optimal regime; this conclusion does not assume separated input-bank forms. Any repeated decoder lines w_g can be grouped into single-slice matrix tensors of rank<=2m_i; choosing theta_b minimal and using Li (lambda=2^theta_b) gives lambda R<=sum_i(2m_i)^theta_b. Cancelling lambda proves (4) for s_out. Therefore A_pre>=s_in-d1-d2 and A_dec>=s_out+r-2d3 as in Section 3, giving
```
A+r>=2r+s_in+s_out-(d1+d2+2d3).
```
At r=(1+o(1))R this is (5-o(1))R minus the quadratic debit. This bound is for a separated homogeneous quadratic stage; it is not claimed for arbitrary circuits since a nonlinear gate can itself produce a new forward derivative.

For a separate all-r bound, count multiplicities m_i of the 2r operand slots on their projective lines. Expand S as the 2r oriented rank-one products; group the first Hessian input bank by those lines (each original operand occurs exactly once there per gate). Use a square-maximizing spectral point with maximal first-two EPR exponent and minimal exponent on the opposite pair to the first bank; such a permutation exists, and the maximum is >=theta while minimum <=theta. The lower phi(S)>=2^theta R and upper phi(S)<=sum_i m_i^theta give
```
sum_i m_i=2r,   sum_i m_i^theta>=2^theta R,   s_in=#groups.
```
For decoder groups n_j we already have sum n_j=r, sum n_j^theta>=R. At theta=3/4 split the term 2r equally between operand and output totals: r+s_in=sum_i(m_i/2+1), r+s_out=sum_j(n_j+1). The minima of (m/2+1)/m^theta and (m+1)/m^theta occur at m=6,3 respectively. This gives
```
A+r>= (2^theta*4/6^theta + 4/3^theta)R - debit
    = (8/3^(3/4))R - debit.
```
For A alone split r equally, using per-group costs m/4+1 and n/2+1, minimum at m=12,n=6 respectively; this gives (8/6^(3/4))R minus debit. All optimizations are for positive integers and certified by the monotone derivative on either side of the displayed minimizers. They make no assumption on multiplicity distribution.

## 5. Border and field scope
The separated-stage statements also hold for rational one-parameter approximate bilinear/quadratic algorithms (coefficients in F(t) or finite algebraic extension of F(t)) with all relevant product gates, linear-stage additions and distinct projective lines counted over the parameter field and with exact specified leading output. Grouping and plane matching are performed over that field. In the spectral bound, each singleton, pair or group is a restriction of a fixed tensor defined over the base algebraic closure: a matrix identity of the corresponding integer rank for a singleton/group, and a geometric border-rank-three diagonal for a pair. Their direct sum degenerates to the limiting target; rational/algebraic Laurent parameters compose and give geometric border restrictions, which remain valid asymptotically by interpolation and finite extension descent. Equivalently, for the pair use the universal rank-three secant closedness over the algebraic closure, and specialize via generic diagonalizable pencil along a further formal perturbation before extracting the leading coefficient. The projective multiplicity and literal transposed linear gate counts are statements over the parameter field itself, not at a singular specialization. The arbitrary-rational-circuit result Theorem A is stated for exact formal rational identities only; its near-rank operand/result derivative planes are not a claim about a numerical implementation.

## 6. Exact reproduction
Run python3 -B verify.py and compare its deterministic JSON output to verified.json. The fixtures verify literal finite-field product/division three-line identities, intersection-plane grouping and rank caps including characteristic two, the explicit Str_q rank-q+1 degeneration coefficient, transpose of actual binary linear DAGs with reconvergent edges and repeated projective output lines, and the integer fourth-power comparisons of every displayed numerical optimizer. They are controls for proof steps, not finite-size multiplication-rank experiments or a substitute for the arguments above. Independent hostile proof reviews and exact coefficient replay passed (36,274 exact controls, byte-identical).
