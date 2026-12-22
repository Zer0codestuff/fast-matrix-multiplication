# F384 — Exact extension-field border gaps on prism CW tensors, and when vectorization closes them

Take two disjoint n-cliques, \(n\ge3\), joined by a perfect matching; give left clique edges weight \(\alpha\), right clique edges weight \(\beta\), and matching edges weight \(\gamma\), all nonzero in the base field. Unmatched cross edges are zero. Put \(w\) generators in each of the \(2n\) legs, scalar edge block times \(I_w\), and the usual unit and one-socle corners; this is the edge sum of F383, not the graph-product tensor. Define
\[
             f(x)=\beta x^2+n\alpha\beta x+\alpha\gamma^2.
\]
At width one over **any** field, the exact base-field split border rank is \(n+2\) if f has a root in the field and \(n+3\) otherwise. Over every finite field, at **all** widths, the precise formula is
\[
 \underline R_K=
 \begin{cases}
     nw+3,&\text{if f is irreducible over K and w odd};\\
     nw+2,&\text{otherwise.}
 \end{cases}
\]
The geometric border is \(nw+2\); the optimal base-field cap admits a polynomial tape by F383. All fields with a root also have the \(nw+2\) answer when infinite. For real nonsplitting weights only width-one equality and the strict \(>nw+2\) obstruction in all widths are asserted here.

Thus the **literal 0/1** graph \(\alpha=\beta=\gamma=1\), every odd n≥3, has F₂ rank cap \(nw+3\) for odd w, whereas F₄ has \(nw+2\) (the quadratic becomes \(x^2+x+1\)). At **even width F₂ already matches the extension**, a sharp vectorization effect rather than an asymptotic heuristic. At w=1, disjoint unions add the local completion objectives while sharing the two corner products; h copies give F₂ border \(2+h(n+1)\) vs F₄ \(2+hn\), for arbitrarily large additive gap at the *same characteristic*. These are high-mode auxiliary tensor border ranks; not matrix multiplication exponent or product-count records. Ordinary rank is a separate parameter.

### 1. Universal lower at possible equality, allowing arbitrary generator deletions

Apply F383's exact formula. Keep generator subspaces \(S_i\subseteq K^w\) on the left and \(T_i\subseteq K^w\) on the matched right, with dimensions \(a_i,b_i\), and let \(h_i\) be the rank of the restricted pair \(I_w\) between them. The cross matching block rank is \(h=\sum_i h_i\), so any full symmetric completion has rank ≥h. Nondegeneracy of \(I_w\) implies \(h_i\ge a_i+b_i-w\). Adding all deletion costs shows that the completion objective is at least \(nw\).

Suppose equality \(nw\) holds. Then every \(h_i=a_i+b_i-w\) and completion rank is exactly h. In particular \(T_i^\perp\subseteq S_i\), \(S_i^\perp\subseteq T_i\). In the rank-h nondegenerate quotient of that completion, the images of both left and right collections span, because their cross block itself has rank h. Thus \(T_i^\perp\subseteq S_i\), whose vectors pair to zero with every right site, lies in the *whole* completion radical. For each distinct left site j its pairing with \(S_j\) is \(\alpha I_w\), so \(S_j\subseteq T_i\). The symmetric argument gives \(T_j\subseteq S_i\) for every \(j\ne i\). Since n≥3, chaining through a third index forces every \(S_i\) equal to a single S and every \(T_i\) equal to the same S. This common S is coisotropic (\(S^\perp\subseteq S\)); the rank-h matrix descends in each site to the nondegenerate quotient \(H=S/S^\perp\) of dimension \(d=w-2\operatorname{codim}S\). In particular d has the same parity as w. At d=0 the quotient equations below are vacuous, which does not weaken the odd-width obstruction.

### 2. Equality forces one self-adjoint quadratic operator

Use the nondegenerate symmetric form H to identify row/column coordinates at all retained quotient sites. The descended left matrix is \(A=\operatorname{diag}(D_i)+\alpha J_n\otimes I_d\), where each \(D_i\) is H-self-adjoint. The right is \(B=\operatorname{diag}(E_i)+\beta J_n\otimes I_d\), cross is \(\gamma I_{nd}\). Rank \(nd\) is equivalent by pivoting on that cross block to \(BA=\gamma^2 I_{nd}\) (equivalently AB as well). No assumed invertibility of any local \(D_i,E_i\) is needed.

At offdiagonal site positions of AB the equation is
\[
        \beta D_i+\alpha E_j+n\alpha\beta I_d=0 \qquad(i\ne j).
\]
Since n≥3, the \(D_i\) are one common D and the \(E_i\) one common E. Then the diagonal equation is \(DE=\gamma^2 I_d\), which together gives \(f(D)=0\). Conversely any H-self-adjoint D with \(f(D)=0\) gives the two constant shifts and an exact rank-nd completion. If f is irreducible and d>0, the action \(K[x]/(f)\) on that d-dimensional space forces d even. Since d≡w mod 2, no deletion or rank-preserving mixture of generator subspaces can attain objective \(nw\) at odd width over any nonsplitting field. For width 1 the argument says precisely that attaining n needs a scalar root (d=1). This is an unrestricted block-deletion lower through F383, not a hypothesis of diagonal-by-generator completions.

### 3. Upper in all claimed regimes

A scalar root \(a\ne0\) gives \(D=aI_w,E=(\gamma^2/a)I_w\), no deletion, rank \(nw\). At width one over any field, choose any nonzero a, use left/right completion shifts \(a,\gamma^2/a\). Then \(AB-\gamma^2 I\) is a scalar times \(J_n\) and has rank at most one, so rank at most \(n+1\) even if an individual A happens singular (cross pivot remains invertible). This is an exact scalar upper when no root.

Over a finite field, divide f by its leading coefficient and write it as \(x^2+s x+u\). A symmetric 2×2 matrix with this characteristic polynomial always exists for irreducible f. In odd characteristic take \(-sI/2+\begin{pmatrix}a&b\\ b&-a\end{pmatrix}\), using \(a^2+b^2=s^2/4-u\): every element of a finite odd field is a sum of two squares by intersecting the two subsets of size \((|K|+1)/2\). In char two take \(\begin{pmatrix}0&\sqrt u\\\sqrt u&s\end{pmatrix}\), since squaring is bijective. Cayley–Hamilton applies. At even w put this operator on coordinate pairs for standard \(H=I_w\), certifying rank nw with no deletion. At odd w do the same on w−1 coordinates, and use the scalar rank-\(n+1\) completion on the remaining orthogonal coordinate; their direct sum is a full completion of rank \(n(w-1)+(n+1)=nw+1\). Together with §2 and F383 this proves the formula. Nonzero leading constant in f makes the operators invertible when used as shifts.

In R with negative discriminant, the quotient argument also excludes equality at *every* width: coisotropic S must be the full positive-definite generator space, and a real symmetric operator cannot annihilate a negative-discriminant real quadratic. For the weighted family \(\alpha=1,\ \beta=1/n^2,\ \gamma=1\), discriminant is negative and width-one exact real/complex border is \(n+3\) vs \(n+2\). One may scale all scalar edge weights by \(n^2\) to make them integral. The sharp larger-width real penalty beyond at least one is not claimed.

### Replay and source fit

Run python3 f384-replay/verify_prism_border_rank_field_extension.py: 4,348 scalar shifted matrix rank checks, exact all-deletion/all-diagonal fixture over F₂/F₃/F₅ (729/4,096/46,656 options), and 41 exact finite even-width gauge checks. Uses elementary Schur and matrix rank identities, not any finite enumeration as a proof of the family. The classical determinant-completion context is [Drton–Sturmfels–Sullivant](https://arxiv.org/abs/math/0509390); the actual tensor equivalence is F383 and the coisotropic parity obstruction above is the new step. No claim for unrestricted higher-order tensors or their generic ranks.
