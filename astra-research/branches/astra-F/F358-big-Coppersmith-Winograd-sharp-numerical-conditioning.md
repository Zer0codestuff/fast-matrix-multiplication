# F358 — Sharp intrinsic numerical conditioning of the big Coppersmith–Winograd tensor

Let \(q\ge2\) and let \(B\) be a nonsingular symmetric \(q\times q\) form over the native \(\mathbb K=\mathbb R\) or \(\mathbb C\). Consider the \(q+2\)-dimensional local algebra with basis \(1,x_1,\ldots,x_q,z\),
\[
             x_jx_k=B_{jk}z,\qquad x_j z= z^2=0.
\]
The usual **big** Coppersmith–Winograd tensor, not the small one, is its full multiplication tensor for \(B=I\) after swapping the two trivial output labels (see [Bläser–Lysikov](https://arxiv.org/abs/1606.04253)). Also consider the restriction retaining the identity and q linear-generator slices but omitting the z slice. Both tensors have exactly the same sharp conditioning exponents below, at their minimum native border count \(q+2\). Max-atom amplitude means the largest product of Euclidean norms of the three factors; bias is joint tensor Frobenius.

* For \(q\ge3\), \(\Gamma_{\min}(\varepsilon)=\Theta(\varepsilon^{-2})\) over **both** R and C, for any allowed B.
* For \(q=2\), the same exponent 2 holds for real **definite** B. For complex B or real **indefinite** B, the exponent is 1.

Thus for the standard big \(T_{\mathrm{CW},q}\), \(q\ge3\), the actual optimal *isolated-product* native RNE error is \(\Theta(u^{1/3})\) at border count. For the standard q=2 it is \(\Theta(u^{1/3})\) over R vs \(\Theta(u^{1/2})\) over C. This uses F327 and its exact-linear-map/continuum-input/ideal-exponent scope; there is no end-to-end fully rounded lower, no improvement to \(\omega\), and no numerical recommendation to deploy CW. The border count itself and the identification with an algebra are classical. We determine max-atom norms **among all approximating tapes**, not the conditioning of one chosen published degeneration.

## 1. Cyclic near tapes give a quadratic relation at every joint eigenprofile

Use only the identity and generator slices for the lower. At \(q+2\) terms, normalize the near invertible identity to I. The normalized near generator matrices \(A_j\) commute and are simultaneously diagonalizable over the native field, with individual projector norms \(O(\Gamma)\). Fix \(j,k\) with \(B_{jk}\ne0\), put \(Z'=A_jA_k/B_{jk}\), and use the cyclic basis formed by \(e,A_1e,\ldots,A_qe,Z'e\), which is close to the exact algebra basis. In particular all \(q+2\) joint generator profiles \(p_i\in\mathbb K^q\) are distinct: repeated profiles would prevent one vector from generating the full eigenspace. The z-profile \(\sigma_i\) is the corresponding product \(p_{ij}p_{ik}/B_{jk}\).

The relations \(A_a A_b e=B_{ab}Z'e+O(\varepsilon)\) expressed in that basis give, evaluated jointly on any node,
\[
       p_i p_i^\top = (\ B+\Delta\ )\sigma_i + C + {\cal E}(p_i),
 \qquad \|\Delta\|,\|C\|,\|{\cal E}\|=O(\varepsilon).
\]
Here C is constant and \({\cal E}\) is linear in the profile; all matrix coefficients are symmetric because the same commutative relation is used on both index orders. The relation first obtained on e extends to every joint line since the e component is nonzero on each (cyclicity). No conjugate transpose is used in the bilinear relation.

## 2. The two-node difference forces all generator eigenprofiles O(ε)

For distinct i,j, subtract the displayed equations:
\[
  p_i p_i^\top-p_j p_j^\top =(\sigma_i-\sigma_j)(B+\Delta)
                                     +{\cal E}(p_i-p_j).
\]
If \(q\ge3\) the matrix on the left has rank \(\le2<q\), whereas a nonzero multiple of \(B+\Delta\) has smallest singular value \(\gtrsim|\sigma_i-\sigma_j|\). Thus for either field \(|\sigma_i-\sigma_j|\lesssim\varepsilon\|p_i-p_j\|\). For q=2 and real definite B, the same inequality follows by inertia: a difference of two real positive rank-one matrices cannot be positive or negative definite in two dimensions; changing a definite multiple of \(B+\Delta\) to such a matrix costs at least its smallest absolute eigenvalue. For q=2 over C, or real indefinite B, this step is not asserted.

The difference matrix therefore has norm at most \(C\varepsilon\|p_i-p_j\|\). The identity
\[
  p_i p_i^\top-p_j p_j^\top
   =\tfrac12\big[(p_i-p_j)(p_i+p_j)^\top+(p_i+p_j)(p_i-p_j)^\top\big]
\]
has Frobenius norm at least \(2^{-1/2}\|p_i-p_j\|\|p_i+p_j\|\), even over C: the cross inner product of the two outer matrices is the nonnegative square modulus of the ordinary Hermitian inner product. Cancel the nonzero difference to get \(\|p_i+p_j\|=O(\varepsilon)\) for every pair. Three distinct nodes suffice to recover \(\|p_i\|=O(\varepsilon)\) for each i by the half-sum of two pair-sums minus the third. Consequently the nonzero target product \(M_{x_j}M_{x_k}\) is approximated by \(A_jA_k=\sum_i p_{ij}p_{ik}\Pi_i\) of norm \(O(\varepsilon^2\Gamma)\), forcing the quadratic pole. This is a joint multi-slice obstruction, not ordinary matrix conditioning of a pencil.

## 3. Affine circuit achieves the quadratic pole and covers the omitted z slice

Take real affinely spanning points \(p_0=0,p_i=e_i\) for \(1\le i\le q\), and \(p_{q+1}=a\) with all \(a_i\ne0\). Their unique affine relation has weights \(\lambda_{q+1}=1,\ \lambda_i=-a_i,\ \lambda_0=\sum_i a_i-1\). Their signed quadratic moment is \(B_0=aa^\top-\operatorname{diag}(a)\). Choosing small magnitudes of \(a_i\) with signs selected as desired gives any inertia, since the rank-one term has norm \(O(\|a\|^2)\), below the least absolute diagonal entry. Thus B0 can be sent to a given real nonsingular B by a fixed real linear congruence; over C use any nonsingular symmetric moment and the corresponding complex congruence. Transform all points accordingly, still retaining the origin. Choose a homogeneous quadratic \(g\) with \(\sum_i\lambda_i g(p_i)=1\), possible since the moment is nonzero. Evaluation of \((1,x_1,\ldots,x_q,g)\) is invertible: affine columns have rank q+1 and the affine relation does not kill g.

Evaluate instead at the scaled \(t p_i\), and identify the physical z coordinate with the evaluation of \(g\). The evaluation matrix is fixed invertible \(W_0\) times \(\operatorname{diag}(1,t,\ldots,t,t^2)\). The resulting diagonalizable multipliers by coordinate variables in the physical index basis have the exact identity, \(x_j\cdot1=x_j\), \(x_jx_k=B_{jk}z+O(t)\) (at t=1 the z coefficient equals the signed moment), and \(x_jz=O(t)\) (degree 3 divided against columns of degrees at most 2). The matrix for g has \(g\cdot1=z\), terms \(g x_j=O(t)\), \(g^2=O(t^2)\), so approximates \(M_z\) too. At every \(t\ne0\) use the ordinary diagonal multiplication tape at these \(q+2\) nodes. The bounded left factors and \(\|W(t)\|\|W(t)^{-1}\|=O(t^{-2})\) give the matching quadratic amplitude at bias \(O(t)\). Below \(q+2\) the identity forbids arbitrarily small bias. This is an elementary real/complex smoothing construction, not a novelty claim about smoothability of the CW algebra.

## 4. Split q=2 case and a discrete corollary

For q=2 and over C or the indefinite real field case, a fixed linear change makes the form hyperbolic, so the algebra is \(\mathbb K[x,y]/(x^2,y^2)\) with \(z=xy\). Here square-zero identities in any near generators force \(|p_{i,1}|,|p_{i,2}|=O(\sqrt\varepsilon)\). The nonzero \(A_1A_2\) then gives the lower \(\Gamma=\Omega(\varepsilon^{-1})\). Evaluate on the product grid of roots of \(x^2=t^2,\ y^2=t^2\) (real ±t available), using the basis \(1,x,y,xy\). All multipliers including \(xy\) differ by \(O(t^2)\) and evaluation-gauge amplitude is \(O(t^{-2})\), proving equality at bias \(O(t^2)\).

For Laurent-polynomial tapes with bias order k, the same profile arguments and integer valuations (F356) imply exact discrete pole \(2k\) in the quadratic-pole cases, or \(2\lceil k/2\rceil\) in the split q=2 case. The above upper families at \(t\mapsto t^k\) or \(t^{\lceil k/2\rceil}\) attain them; add a fixed \(t^k\) identity profile in any generator slice if the bias order must equal k exactly. In every case the smallest polynomial-factor leading power is 2. The two notions must not be conflated.

## Prior and replay

[Bläser–Lysikov, On degeneration of tensors and algebras](https://arxiv.org/abs/1606.04253) and [Landsberg–Michałek on abelian tensors](https://arxiv.org/abs/1504.03732) provide classical algebra/smoothability context, including the big CW tensor. Standard CW degenerations do not by themselves prove the amplitude lower for arbitrary coefficient-dependent tapes. The two-point difference plus inertia/singular-value control is the new part recorded here; no absolute priority claim. Replay `python3 f358-replay/verify_big_cw_circuit_and_split_exception.py` checks all algebra slices rationally using fixed congruence-free moment signatures and the q=2 split exception, plus exact pair-difference tests. No publication.
