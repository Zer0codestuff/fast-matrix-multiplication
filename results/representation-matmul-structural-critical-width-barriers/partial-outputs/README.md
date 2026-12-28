# The critical-width representation barrier survives arbitrary linear output measurements of independent blocks

28 December 2026. A stronger standalone consequence of the [full-representation-block barrier](../full-blocks/README.md). Allow the same arbitrarily many (d_l\times d_l) multiplication blocks but require each block to compute **only a specified collection of independent linear measurements of its product**, not necessarily all output entries. The internal inputs of each block are still arbitrary independent (d_l\times d_l) matrices in the computational primitive; different blocks' inputs are also independent in the direct-sum primitive, although the reduction subsequently plugs in encodings of the common original input. The output measurements may be arbitrary linear combinations, different per block, even parameter-dependent in a border realization. Only one original input encoder (here (B)) has the representation-style factorization of its entry coefficients.

Let (A) be (a\times b), (B) be (b\times c), and for each block encode (A_{ij}\mapsto U_{ij}^{(l)}), (B_{jk}\mapsto W_j^{(l)} X_k^{(l)}), all matrices of side (d_l). Suppose the final exact or border decoding is a linear combination of specified product measurements in each block. Let (q_l\le d_l^2) be the dimension of the actual span of the measurements used by the final decoder (zero-dimensional blocks can be deleted). Then unconditionally
```
abc <= sum_l q_l min(b,d_l^2).                                        (1)
```
Conditional on the named 24 November 2026 square asymptotic-rank theorem over the field, and standard asymptotic spectral duality, the direct sum (S) of those **independent full-input, partial-output** bilinear maps satisfies
```
BR(S), R(S) >= sum_l q_l d_l^(1/4) >= ac b^(1/8),                     (2)
formal work(S) >= ac b^(1/8)/2.
```
Thus the same polynomial critical-width obstruction (\Omega(N^{33/16})) holds even if the group-representation or other factorized-input compiler never computes any unneeded block output coefficients. This addresses arbitrary partial **outputs** but does not force the cost of the independent full-input primitive on an algorithm that only computes after restricting its inputs to the suitably correlated encoded original matrices. Nor does it assert anything about arbitrary ordinary matrix multiplication, STPP, arbitrary oblique input encoders, modular group algebras without this factorization, or support-rank embeddings.

The new general ingredient is a spectral coverage lemma for any nonzero output restriction (T_{L}) of a rectangular multiplication tensor (M_{a,b,c}) to (q) independent linear forms. For every spectral point (F) (after scalar extension to an algebraically closed field if needed),
```
F(T_L) >= q/(ac) F(M_(a,b,c)).                                        (3)
```
No use of the recent rectangular exponent geometry or semidirect spectral inequality is necessary. For square (d), (3) and a single square-maximizing point yield (q d^{\omega-2}), simultaneously for every (d,q,L). Coordinate degeneration of a dual output plane uses the ordinary torus argument as in our earlier authorized [thin-rank substitution checkpoint, commit 7ad32f6](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/7ad32f699b067a7da852be44ae532e51b7dd007c); the covering argument here needs no thin-rank theorem.

## 0. Scope and direct prior

[Finite Matrix Multiplication Algorithms from Infinite Groups, ITCS 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/html/LIPIcs.ITCS.2025.18/LIPIcs.ITCS.2025.18.html), §2.1 Definition 2.1, Theorem 2.2 proof equations (2.1)–(2.2), and §2.2 Theorem 2.6, encode the two original matrices through selected finite-dimensional representations of an arbitrary group and separate desired output coefficients by linear combinations of representation entries. Those maps have (B_{jk}\mapsto\rho(y_j)\rho(z_k)^{-1}), so (1) is the same literal factorization, whether exact or in a one-parameter family. Their stated reduction invokes full representation products. This supplement also covers replacing those products by arbitrary output-linear measurements, as independent full-input primitives, with fused execution permitted. Ordinary square exponent `omega=9/4` is the named conditional [OpenAI 24 November 2026 theorem](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026).

Fresh 28 December searches of arXiv/GitHub/2025–26 primary sources for projected matrix multiplication output-rank spectral bounds, arbitrary output subspaces, symmetry coverage, and partial representation-block computation found no equal-scope partial-output route barrier. Coordinate torus degeneration and tensor-power amortization are standard; the conclusion from their combination with the physical-index rank charge is the claim. This is a bounded prior-art check, not an absolute precedence assertion.

## 1. Spectral output coverage (3)

Let (L:F^{ac}\to F^q) be the full-row-rank output measurement matrix. Its rows index linear functionals on the ordinary (ac) output entries. Number output entries lexicographically (r=ci+k), zero-based, and multiply column (r) of (L) by (t^r=t^{ci}t^k). This is an ordinary simultaneous row scaling of (A) and column scaling of (B); multiplication of an output coordinate by (t^{ci+k}) can be achieved by those two invertible transformations when (t\ne0). Row-reduce (L) to echelon basis with pivot entries (1), every entry before its pivot zero, and distinct pivots. For the row with pivot (r_s), multiply the row by (t^{-r_s}). This is another invertible transformation on the measured output for every (t\ne0). The resulting matrix is polynomial in (t), and at (t=0) each row is exactly its pivot coordinate vector; the pivot set (E\subseteq[a]\times[c]) has cardinality (q).

Let (T_E) denote multiplication with just the coordinates in (E) as output. The preceding explicit local maps show that (T_E) is a degeneration of (T_L); hence (F(T_E)\le F(T_L)) for every spectral point. To recall why this works with the usual restriction spectrum rather than postulating continuity, take any (h)th tensor power of the polynomial family. Its (t^0) coefficient is (T_E^{\otimes h}), while the degree is (O_{a,b,c}(h)). Interpolation from that many plus one distinct nonzero parameter values expresses the coefficient as a linear combination of local transforms of (T_L^{\otimes h}), realizable as a restriction of a direct sum of (O(h)) copies. Multiplicativity and additivity followed by (h)th roots prove the inequality. We use infinite algebraically closed scalar field so enough nodes exist. An underlying finite-field lower for geometric border rank or formal work follows by scalar extension; it is not necessary to interpolate in a fixed small base field.

Now (T_E^{\otimes h}) is the product (M_{a^h,b^h,c^h}) with output set (E^{\otimes h}) of size (q^h). Put (P=(ac)^h), (Q=q^h). A uniformly random independent row and column permutation sends any given output position into the mask with probability (Q/P). Draw
```
m_h = ceil((P/Q)(log P + 1))
```
independent pairs. The probability that a given coordinate is missed by every permuted mask is at most `exp(-m_h Q/P)`, and the union bound on all (P) coordinates is at most (e^{-1}<1). Thus there is a literal family of that many copies covering all output coordinates. Each copy is obtained by the corresponding row and column relabeling of both input and output coordinates, with the shared inner coordinate untouched. Assign each output coordinate to its first covering copy. Restrict its output mask to those assigned positions. Copy the common inputs into all blocks by linear maps, undo permutations on the partial outputs, then combine the disjoint coordinate assignments. Therefore (M_{a^h,b^h,c^h}) is a restriction of the direct sum of (m_h) copies of (T_E^{\otimes h}).

By the defining spectral rules,
```
F(M_(a,b,c))^h <= m_h F(T_E)^h.
```
Taking (h)th roots and using (m_h^{1/h}\to ac/q) proves (3). The degenerate case (ac=1,q=1) is trivial and the same expression yields 1. No independence of output coordinates within a tensor is assumed: only the coordinate mask's literal output restriction and the whole-product invariance under row/column permutations are used. The order of operations keeps the mask dimension (q) exactly, including arbitrary initial oblique measurements.

## 2. The independent partial-output block rank charge

Use the reshuffle from the full-block proof: coefficient of (A_{ij}B_{j'k}) in output (o=(i',k')), placed in row ((i,k,j)), column ((o,j')). The ordinary matrix is the identity of size (abc). For block (l) with side (d=d_l), let (\Lambda_{o,pq}) be the composite final decoder coefficient of its product entry (p,q). The vectors (\Lambda_{*,pq}) as (p,q) vary span a space (D_l) of dimension at most (q_l). The column-side space of the reshuffle is therefore contained in (D_l\otimes F^b), giving rank at most (bq_l). Independently the literal contribution is
```
H_l[(i,k,j),(o,j')] =
   sum_(p,q,s,t) U_ij[p,s] X_k[t,q] W_j'[s,t] Lambda_o[p,q].
```
All right-side vectors lie in (D_l\otimes\operatorname{span}\{ (W_{j'}[s,t])_{j'} : s,t\in[d]\}). The second factor has dimension at most (d^2), so the rank is at most (q_l d^2). This improves the full-block (d^4) charge to the actual measured output dimension. Summing and taking rank yields (1). As before, matrix rank at most this sum is a closed condition; Laurent/analytic maps and leading-coefficient limits are allowed even with individual cancelling poles. For a parameter-dependent measurement map choose (q_l) to be its generic rank over the coefficient field. The rank guards are then valid there, and pass to the regular total tensor's specialization.

Choose a common spectral point maximizing square matrix multiplication under the named theorem, so (F(M_d)=d^{9/4}) for every (d) by consecutive-power padding. For its full independent inputs and measured output map (L_l), the actual block tensor (T_l) has value (F(T_l)\ge q_l d_l^{1/4}) by (3). One may replace the implemented measurements by a basis of the span of those actually used; this only applies a linear output restriction and hence cannot increase complexity. Thus the direct sum (S) of the independent partial-output source primitives has (F(S)\ge\sum q_l d_l^{1/4}). Asymptotic rank, ordinary rank, and geometric border rank dominate (F(S)). This covers arbitrary fused algorithms for the independent source maps, without finite-rank direct-sum additivity or separate cost accounting.

For any (b,d\ge1),
```
min(b,d^2) <= b^(7/8) d^(1/4).
```
If (d^2\ge b), this follows from (b^{1/8}\le d^{1/4}); if (d^2\le b), from (d^{7/4}\le b^{7/8}). Apply this term by term to (1), proving (2). The formal work lower follows from the usual two-product mixed-jet bilinearization (including division) exactly as in the main full-block result. Scalar extension allows finite-field statements under the named all-field asymptotic-rank theorem. In a parameterized border realization one uses the field of generic coefficient functions (or any containing field) for the independent block primitive; the named all-field theorem applies there, and the structural rank limit passes to the target.

At the critical shape (a=c=N,b=\lfloor\sqrt N\rfloor) the bound is (\Omega(N^{33/16})). The structural inequality (1) does not assume the named exponent. Unlike the full-block theorem, its cost corollary here is still valid when the selected representation blocks are computed only through arbitrary specified output-linear measurements. It is not a claim about implementations which exploit additionally correlated **input** restrictions; that excluded class contains ordinary rectangular multiplication itself by appropriate padding.

## Reproduction

`bash replay.sh` uses exact finite-field RREF and torus-polynomial pivots, exhaustive small coordinate-mask coverage, tensor-power product masks with literal row/column relabeling and first-cover assignment, random actual partial output decoder span tests on complete reshuffled coefficient tensors, and integer powers of the degree guard. The named asymptotic-rank theorem and spectral rules are mathematical inputs, not inferred from finite fixtures.
