# Proof of the completed local ring

## 1. Scheme, normalization, and notation

Write the ordinary cyclic matrix multiplication tensor as

\[
T=\sum_{a,b,c=0}^{5} E_{ab}\otimes E_{bc}\otimes E_{ca}.
\]

A formula is an ordered list of 153 rank-one tensors. The Brent scheme equates their sum to \(T\) in all 46,656 coordinates. Work in the open chart at the supplied integral formula where the original leading coefficients in banks 1 and 2 of each term stay nonzero. Normalize those two coordinates to 1 and absorb their product in bank 0 without changing a term tensor. The remaining affine chart has \(153(108-2)=16,218\) coordinates. All tangent ranks below refer to this normalization; the unnormalized open chart has an additional smooth factor of dimension 306. The labels of the three banks are cyclic.

Let \(A\) be the completion at the supplied formula. Our proof gives explicit formal maps in both directions after identifying its 165-dimensional tangent space. The statement is algebraic; no numerical dimension estimate is used.

## 2. Tangent dimension and elementary shears

There are 105 independent infinitesimal physical actions: the three index-space general linear actions, modulo their three scalar redundancies. Their differential applies one adjacent sandwich action to the two incident factors in opposite directions and normalizes the scalar gauges. All 108 obvious generator directions are checked exactly; the physical directions have span 105 after normalization. A stabilizing determinant minor is a unit at the base, so the 105 chosen generators give a formal physical coordinate chart. For example take three matrices of the form \(I+M\) on chosen tangent complements and act cyclically by \(X_h\mapsto P_{h-1}^{-1} X_h P_h\).

The original factor lists have 48 oriented shared-ray shears, labeled 0 through 47 in the verifier's order. If terms \(i,j\) have first relevant factors \(f,g\) with \(f=\lambda g\), the paired adjustment is

\[
 U_i\longmapsto U_i+s U_j,\qquad V_j\longmapsto V_j-\lambda s V_i
\]

in the next and previous banks, respectively. Their sum is preserved, including when the scalars are in a local coefficient ring. The ratio \(\lambda\) is computed using a fixed original common nonzero coordinate, hence the denominator is a unit as a formal power series. These 48 tangent directions are independent modulo physical actions. Normalize each symbolic or numeric chart after the updates without changing the rank-one term tensors. Rescale each shear parameter by a nonzero constant if necessary to match the verified tangent basis.

The remaining 12 directions are tangent derivatives of the attached Laurent chart. The derivatives of the two compensations below vanish at the base. The 12 derivatives are verified to be in the rational Jacobian kernel and independent modulo all 153 previous directions, so \(\dim\ker J\ge165\). Exact modular elimination over \(\mathbb F_{101}\) gives \(\operatorname{rank}J\ge16053=16218-165\). Thus both ranks are equalities, and the 165 directions form a basis over \(\mathbb Q\).

For the augmented-quadratic calculation we use adjusted old coordinates. The chart slopes in positions 54, 55, 59, relative to the old tangent vectors \(v_i\), are \(v_{54}-v_{21}\), \(v_{55}+v_{32}\), and \(v_{59}-v_0+v_5\), respectively. The other slopes agree with their old tangent vectors. The standalone verifier extracts the slopes from the tape and recovers the old tangent vectors for the quadratic rank check. This change is triangular and invertible; the graph is given in the *adjusted chart coordinates*.

## 3. Exact 12-parameter chart and the six conditional shears

Let the 12 chart axes be \(48,\ldots,59\). Set \(t_{54}=x_{54}\), and write \(u_h=1+\sigma_h x_h\) on the other axes, with signs read from the verifier. These eleven \(u_h\) are units at the base. The tape lists the polynomial/Laurent numerators \(P_{i,h}\) of the factor matrices, all with the common denominator \(Q=1-t_{54}^2\). The verifier proves coefficientwise

\[
\sum_i P_{i,0}\otimes P_{i,1}\otimes P_{i,2}=Q^3 T.
\]

This is an identity of Laurent polynomials, with positive powers only in \(t_{54}\). Every supplied numerator and its derivative is tested at the base and the 153-summand identity includes all other exponents, not just a sparse expected support. No denominator vanishes at the base.

On this chart, restore the common bank-2 lines of terms 104/145 and 107/148 by pre-applying elementary shears

\[
 s_{21}=t_{54}^2/(1-t_{54}^2),\qquad s_0=-(u_{59}-1)^2/u_{59}.
\]

The common rays required to perform these two compensations hold identically before compensation. Their legality and effect follow by cleared two-factor polynomial identities. The changed bank-2 factors are exactly those of terms 145 and 107; the other affected coordinates are in bank 0 of term 6 and bank 1 of term 2, which occur in no native shared ray in that bank. The compensations are regular and have order at least two at the base.

After compensation every native shared ray is exact except potentially six oriented rays, with these sufficient restriction conditions:

| Shears | Set these chart coordinates to zero |
|---|---|
| 8 and 9 | 50, 52, 53, 56, 57, 58 |
| 12 and 13 | 50, 56, 57 |
| 14 and 15 | 52, 53, 58 |

Their exact identities are verified simply by substituting the corresponding Laurent units to 1 and testing cross minors. Each of these restrictions is enforced whenever the indicated shear is enabled on a graph face, because every listed pair is an edge of \(E\).

## 4. One scheduled chart on all coordinate faces

For shears define a dependency \(i\to j\) when shear \(j\) writes one of shear \(i\)'s common factors. This means \(i\) must precede \(j\), unless they are mutually incompatible. All bidirectional dependencies are edges of \(E\); after removing those pairs the directed dependency graph is acyclic. The verifier computes a single topological order. On any graph face, at most one end of a bidirectional dependency is active. Thus, for any active shear, no earlier active shear has written either of its common factors. Each of the 48 values can be inserted in that same single formula, taking the inactive ones to zero. At an inactive shear the paired update acts as the identity regardless of its ratio.

Therefore on a face the exact 12-parameter chart, the two compensations, the scheduled shared-ray shears, and the physical action together give an exact formal family. The construction uses the same fixed pivot ratios, rational expressions and evaluation order on every face and consequently agrees literally on their intersections. In particular it defines a single exact chart over the coordinate arrangement ring

\[
 B=\mathbb Q[[p_1,\dots,p_{105},x_0,\dots,x_{59}]]/(x_i x_j:\{i,j\}\in E).
\]

Indeed, the edge-monomial ideal is the intersection of the coordinate prime ideals of the maximal independent sets, so an identity holding on all faces holds over \(B\). The graph uses 60 selectors, 48 shears and 12 chart coordinates. Formal physical directions \(p_i\) are independently allowed on every face. No face is inferred from sampling: the schedule and Laurent identities are the exact proof. The 144 dense face replays are an independent falsification check.

## 5. The proof that there are no other local equations or branches

Choose formal tangent coordinates for \(A\) using the preceding basis. To do so, solve the independent first-order equations in the 16,053 complementary directions using the formal implicit function theorem. Let \(I\subset\mathbb Q[[p,x]]\) be the resulting ideal in 165 tangent coordinates, so \(I\subset(p,x)^2\). The quotient of the quadratic Taylor defect by the image of the Jacobian gives quadratic initial forms of \(I\): combine the original equations to cancel their full linear part and restrict the quadratic part to the tangent space. Eliminating the complementary directions cannot change those quadratic initial forms.

Let \(J_E\) be the graph's edge ideal in the ordinary graded polynomial ring. The compatible chart constructed above yields a continuous map \(A\to B\) with the identity first-order map in the chosen bases. Hence the induced map from the graded polynomial ring to \(\operatorname{gr}B\) is the standard quotient, so \(\mathrm{in}(I)\subseteq J_E\). In particular all quadratic obstructions belong to the 36-dimensional degree-two space spanned by the edges. This argument also applies if there were other equations involving physical coordinates.

For the reverse inclusion it is sufficient to prove that there are at least 36 independent quadratic obstructions, without reconstructing rational expressions for each one. The verifier appends the 236 nonzero quadratic-defect columns (the 60-selector coordinate pairs have many zero defects) to the exact Jacobian modulo 101. Their residual columns mod the Jacobian have rank 36. We already know that the rational Jacobian rank is the same as the modular Jacobian rank. The rank of the rational augmented matrix is therefore at least 16,053+36, since an exact minor is nonzero modulo the prime. Thus the rational quadratic obstruction rank is at least 36. The fact that all 36 edge forms occur independently now follows from the preceding containment and dimension, even though the augmented test used the old tangent coordinates. Therefore \(J_E\subseteq\mathrm{in}(I)\), so equality holds.

The induced map \(A\to B\) is an isomorphism: it is an isomorphism on associated graded rings, and both are complete and separated for the maximal-ideal filtration. Injectivity follows by taking the first nonzero homogeneous initial form; surjectivity follows by lifting each successive degree and taking the resulting convergent series. This proves the claimed completed local ring. In particular higher-order obstructions and hidden nilpotents are excluded, not merely unobserved.

A maximal independent set of size \(s\) gives one reduced smooth formal branch of dimension \(105+s\). The component histogram is computed exactly by enumerating the maximal independent sets of each connected component and taking the product. The graph has 32 isolated vertices and five nontrivial components of sizes \(3,3,3,3,16\). The unique maximal dimension is \(105+50=155\).
