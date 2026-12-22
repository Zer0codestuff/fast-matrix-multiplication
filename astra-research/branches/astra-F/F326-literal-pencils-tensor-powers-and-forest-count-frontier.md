# F326 — Minimum-border tensor powers and a sharp full-count conditioning diagram for forests

Two new statements about literal 0/1 coordinate restrictions of matrix-vector multiplication. Lower bounds are for arbitrary real or complex bilinear approximants at the given count, not just ones using the displayed deformations. Exact norm constants are allowed to depend on each fixed target and count; no whole-matrix unrestricted rank claim.

## 1. Forest pencils: every count, two distinct conditioning phases

Let \(G=(U,V,E)\) be a bipartite forest (isolated vertices allowed), \(D=|U|+|V|\), \(p=|E|\), and \(\nu\) its maximum matching size. With one independent scalar \(y_e\) per edge define the literal pencil
\[
  T_G(x,y)v=\left(xI_D+\sum_{e=(a,b)\in E} y_e E_{a,b}\right)v,\qquad
       a\in U,\quad b\in V .
\]
Write \(B_R(\varepsilon)\) for the infimum of the maximum product of the three Euclidean factor norms over bilinear tapes of at most \(R\) products approximating \(T_G\) in tensor Frobenius norm to \(\varepsilon\) (any equivalent norm at fixed dimensions gives the same phases). For both real and complex coefficients,
\[
\begin{array}{c|c}
\text{scalar product budget}&B_R(\varepsilon)\quad(\varepsilon\downarrow0)\\ \hline
R<D & \text{not feasible near the target}\\
D\le R<D+p-\nu & \Theta_G(\varepsilon^{-1})\\
D+p-\nu\le R<D+p & \Theta_G(\varepsilon^{-1/2})\\
R\ge D+p & \Theta_{G,R}(1).
\end{array}
\]
Empty bands are omitted. The same holds for rational and Gaussian rational coefficients without a height bound. In particular exact rank is \(D+p\) (indeed over every field), border count is \(D\) over the real or complex field, and the matching number marks the **full sharp conditioning transition**, not just the border-count endpoint. A star with \(p\) leaves has exponent 1 at every count through \(D+p-2\), and exponent \(1/2\) only when one product short of exact. A matching has exponent \(1/2\) at all counts from border to one below exact. These pencils all have the same square-zero nilpotent index 2, showing that the largest Jordan block of any one slice alone does not control conditioning with several independent left slices.

### Upper count and condition bounds

Encode the forest orientation from V to U, set \(N_*=\sum_{(a,b)\in E}E_{a,b}\), \(S=I+t^{-1}N_*\). For each forest edge choose a diagonal integer potential \(D_e\) whose value difference \(D_e[b]-D_e[a]\) along the directed edge-gradient is one on that edge and zero on every other edge; remove the edge and put a 0/1 constant on the resulting two sides. There is no cycle consistency constraint. Since \(N_*^2=N_*D_eN_*=0\),
\[
 S(tD_e)S^{-1}=tD_e+[N_*,D_e]=tD_e+E_{e}.
\]
Thus all perturbed slices are diagonalized by one \(S\), and the \(D\)-term tape consists of projectors \(S E_{ii}S^{-1}\) and their scalar diagonal coefficients. Because \(N_* E_{ii}N_*=0\), each projector norm is \(O_G(t^{-1})\), not \(O(t^{-2})\); bias is \(O_G(t)\). This yields the first feasible band and border count \(D\) (lower by the invertible x slice).

Now keep a maximum matching and represent each of the \(p-\nu\) other edges exactly with one product and coefficient \(y_e\). In the remaining disjoint matched \(2\times2\) blocks replace \(E_{a,b}\) by \(E_{a,b}+t^2 E_{b,a}\) (eigenvalues \(\pm t\), projector norm \(O(t^{-1})\)). Isolated identities are used unchanged. The \(D+p-\nu\) terms approximate to \(O_G(t^2)\); all are rational when \(t\) is rational. Finally scalar schoolbook on the x slice plus one product per edge gives exact \(D+p\), and any bounded-length tape for a nonzero target has amplitude \(\Omega_{G,R}(1)\) even under approximation by the triangle inequality.

### Robust annihilation of coefficients and missing singular values

This step also applies to any pencil with an identity slice and an injective nilpotent subspace of \(p\) independent remaining coordinates. Normalize each left form \(a_t\) to Euclidean norm one, absorbing its norm into the output/input rank-one matrix \(B_t\), so \(\|B_t\|_F\le B_R\) for the chosen tape (use \(\Gamma\) for its realized amplitude). The approximate slice map restricted to the y hyperplane has smallest singular value bounded below by \(c_G>0\), since the target edge matrices are orthonormal in Frobenius norm and the approximation is small. If \(A\) is the \(R\times p\) matrix of restricted left forms, this map factors as \(BA\), with \(\|B\|\le\sqrt R\,\Gamma\), so \(\sigma_{\min}(A)\ge c_G/(\sqrt R\,\Gamma)\).

Choose an invertible \(p\)-row submatrix \(A_*\) of maximum absolute determinant. By Cramer, every row of \(A\) is a combination of the selected rows with coefficients of magnitude ≤1 (otherwise one row replacement improves the determinant). Thus \(A=C A_*\) with \(\|C\|\le\sqrt{Rp}\); consequently \(\sigma_{\min}(A_*)\ge c_G/(R\sqrt p\,\Gamma)\). Solve the selected \(p\) equations \(a_t(1,\xi)=0\). Their constants have magnitudes ≤1, so \(\|\xi\|\le C_{G,R}\Gamma\). The approximate slice at this point has rank ≤\(R-p=D-v\), \(v=D+p-R\). Its operator-norm distance from the exact slice \(I+N(\xi)\) is ≤\(C_{G,R}\varepsilon(1+\Gamma)\).

The nonzero singular values of the off-diagonal \(N(\xi)\) reduce \(I+N(\xi)\) by orthogonal/unitary block coordinates to \(2\times2\) matrices \([1,\sigma;0,1]\), plus identity blocks. Each nonzero \(\sigma\) contributes exactly one singular value below 1. The underlying rank is at most \(\nu\) by the matching condition for a nonzero minor. If \(v>\nu\), the \(v\)-th smallest singular value of the target slice is at least 1; any rank-\((D-v)\) slice is at least that far away, by the min–max characterization (or restricting to the kernel of the candidate). Thus \(\varepsilon(1+\Gamma)\gtrsim 1\). If \(1\le v\le\nu\), simply use the smallest singular value, at least \(1/\|I-N(\xi)\|\gtrsim(1+\Gamma)^{-1}\). This yields \(\varepsilon(1+\Gamma)^2\gtrsim1\). Both lower bands are sharp. In exact arithmetic over any field, the same annihilation works by linear independence alone and the residual slice \(I+N(\xi)\) is always invertible; hence \(R\ge D+p\). No asymptotic conditioning hypotheses are used for that exact count.

## 2. Jordan tensor powers: sharp field exponents without structured approximants

For \(d\ge2,h\ge1\) set \(D=d^h\) and let \(A_j\) be the superdiagonal Jordan shift \(J_d\) in physical factor \(j\), identity in the others. The \(2^h\) left slice matrices are \(A_S=\prod_{j\in S}A_j\), \(S\subseteq[h]\), including \(A_\varnothing=I_D\). These are a literal 0/1 matrix-vector restriction \(\bigotimes^h(xI+yJ_d)\) after treating the tensorized left coordinates as independent scalars \(x_S\). Their supports are disjoint, and the mixed product \(\prod_j A_j^{d-1}\ne0\).

At the minimum \(D\)-product border count, the sharp amplitude exponents are
\[
 \Theta\big(\varepsilon^{-h(d-1)/2}\big)\quad\text{real},\qquad
 \Theta\big(\varepsilon^{-h(d-1)/d}\big)\quad\text{complex}.
\]
Rational field variants as in F325. A nearby \(D\)-term tape has invertible first slice \(M_0\), hence all normalized slices \(K_j=M'_{\{j\}}M_0^{-1}\) simultaneously diagonalizable with a common rank-one spectral resolution \(E_t M_0^{-1}\) (actual first-slice term \(E_t\)). This follows from shared invertible factor matrices, not an assumption of separated approximants. Each \(K_j\) differs from its \(A_j\) by \(O(\varepsilon)\). Over real coefficients \(\operatorname{tr}K_j^2=O(\varepsilon)\) and all actual eigenvalues are real, so they are \(O(\sqrt\varepsilon)\); over complex coefficients \(\|K_j^d\|=O(\varepsilon)\) gives \(O(\varepsilon^{1/d})\). The nonzero mixed limit of \(\prod_j K_j^{d-1}\) and the shared resolution force the displayed lower rates. Tensor the \(d\)-term F325 companion upper tapes in each factor to attain these exponents, including the first slice unchanged. This upper may be structured, but lower is not. All asymptotics here hold with fixed \(d,h\); they are not uniform as \(h\) grows unless constants are tracked.

There is also a quantitative lower beyond minimum count. The \(p=2^h-1\) nonconstant slices are independent and every linear combination \(N(\xi)\) lowers the total product-basis degree, hence \(N^{H+1}=0\) with \(H=h(d-1)\). Exact annihilation as above gives the general exact count lower \(D+2^h-1\) (no equality asserted, except the single-block case). For any \(D\le R<D+2^h-1\), the same max-volume annihilation and inverse bound
\[
 \|(I+N(\xi))^{-1}\|\le\sum_{j=0}^{H}\|N(\xi)\|^j\le C(1+\Gamma)^H
\]
force \(\Gamma\gtrsim\varepsilon^{-1/(H+1)}\). If \(v=D+p-R\) is sizeable, the crude determinant estimate also gives \(\sigma_{D-v+1}(I+N)\gtrsim(1+\Gamma)^{-(D-v)/v}\), since \(|\det(I+N)|=1\) and all singular values are ≤\(C(1+\Gamma)\). This yields the stronger of exponent \(1/(H+1)\) and \(v/D\) in that range, with no sharpness claim for the positive surplus range of these Jordan powers. The sharp matching threshold in §1 is a different result, not a purported solution of the Jordan surplus problem.

## Replay and prior scope

Run `python3 f326-replay/check_forest_and_tensor_power_pencils.py`. It checks forest gradient potentials, exact signed rational shear and matching-coefficient tensors, max matching counts, and scale bands for ten forest cases (4968 coefficients); six tensor-power fixtures verify disjoint literal slice supports and the correct nilpotence index of their nonconstant span. F325 separately checks the Jordan companions. The exact substitution idea and matrix pencils/degeneration framework are prior; for closest background see [de Silva–Lim](https://arxiv.org/abs/math/0607647) and [Goulart–Comon](https://doi.org/10.1016/j.laa.2018.09.031). The statement here uses **quantitative** max-volume annihilation and exact singular-value deficiencies to match the conditioning exponents over every product budget for forests. No unrestricted MM claim, no priority assertion over generic approximate tensor decompositions, no publication.
