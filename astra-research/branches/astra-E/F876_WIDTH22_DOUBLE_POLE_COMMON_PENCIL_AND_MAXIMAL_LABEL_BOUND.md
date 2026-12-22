# F876. At the double-pole boundary the normal jets form one common matrix pencil

Private necessary theorem, not an unrestricted width-eight lower. Consider a saturated length (3t) full (\langle 2,2,t\rangle) arc of error order (m>0) over an algebraically closed field, with (P=2m). Let (H=\{i:P_i=2m\}) be the actual maximum-pole labels, (h=|H|). Choose a common pivot and normalize the primitive short factors to (A_{i,11}=1) (absorbing only units). Write `κ_i = [det(A_i)/ε^m]_0`, and let (C_2\subseteq k^H) be the evaluation space of all homogeneous quadratics on the primitive short residues. It contains the constant 1.

There is one **fixed** (h\times h) matrix (R) such that
[
           \operatorname{nullity}\bigl(I-\operatorname{diag}(\kappa-q)R\bigr)\ge t
           \qquad \text{for every }q\in C_2.                       \tag{1}
]
It is not a family of unrelated matrices for the different repairs. As a consequence (h\ge 2t). If a set (Z\subseteq H) has surjective quadratic evaluation and admits a quadratic evaluation vector vanishing exactly on (Z), then (h\ge2t+|Z|). In particular if (C_2) is evaluationally uniform of rank (\rho\) (every (\rho) label evaluations are independent), then (h\ge2t+\rho-1). This is stronger at (P=2m) than merely a Hamming distance (t), and uses ONLY maximum-pole labels, not all labels in their span.

## 1. Why the same matrix survives all quadratic repairs

Fix a quadratic Q in the four short coordinates. The differential of the determinant quadratic under common short linear changes is onto the space of quadratics, including char 2 (its polar matrix is invertible). Explicitly all quadratic forms are (a^T J E a) for suitable matrix E: choose a triangular coefficient matrix for the desired polynomial and multiply by the inverse of the polar matrix J. Thus apply an integral short map (G=I+\epsilon^m E) for which the determinant changes by (-\epsilon^m Q) through first order. After the change, **renormalize** each new pivot (A'_{i,11}) to one. This can only change each primitivized short vector and scalar by units congruent to 1 modulo `ε^m`, so the limiting ratios and scalar units are unchanged and the new normal first coefficients are `κ_i-Q(A_i^0)`. Long factors remain literally unchanged. The tensor is still (M+O(\epsilon^m)).

Let F be the split cross-flattened matrix of the original tensor (native value I), and F' that of the changed tensor. In F875's notation set `B,C` to the two complementary-channel factor matrices (unchanged); define the integral matrix
[
                    R_0=\epsilon^{-m}\mathcal B F^{-1}\mathcal C.
]
It is integral by F875, which applies to every unweighted pair including diagonal. Likewise use F' for (R'_0). Their difference modulo ε is the contraction of the rearrangement of (- (E\otimes I\otimes I)M) by the same primitive long factors. Every width block of this native linear variation is a scalar times the identity; any contracted entry is a linear combination of physical entries of the primitive (S_{ji}^0), ALL zero by F875. Hence (R'_0=R_0\bmod\epsilon). This is the essential invariance, not just that the same G preserves error order.

The rank-one-completed tensor (F'-D') has rank at most (3t) by F851. At (P=2m), write (D'=\epsilon^{-m}\mathcal C \Lambda'\mathcal B) with integral diagonal `Λ'`; after reduction its i-th entry vanishes off H and on H is the scalar unit times `κ_i-Q(A_i^0)`. Over the Laurent fraction field, the kernel of (I-\epsilon^{-m}F'^{-1}\mathcal C\Lambda'\mathcal B) is isomorphic to that of (I-\Lambda' R'_0) by the elementary (I-AB/I-BA) kernel isomorphism: B and A restrict to inverse maps on the kernels. The first kernel has dimension at least t as the matrix is equivalent to (F'-D') of size (4t). Rank semicontinuity of the integral second matrix preserves this nullity. Its rows off H are identity rows; restrict to the H principal block and absorb the scalar units into the corresponding rows of ([R_0]_0). This is exactly (1).

## 2. Two disjoint kernels of one pencil

Choose q matching κ on a set Z with the stated interpolation property, and choose e from the same evaluation space vanishing exactly on Z. For every scalar λ replace q by (q+\lambda e). In (1) the Z rows are identity rows. On the complement (S=H\setminus Z), diagonal (E=\operatorname{diag}(e|_S)) is invertible; the surviving pencil is
[
 A+\lambda B= I-D R_{SS}+\lambda E R_{SS},\qquad
 D=\operatorname{diag}((\kappa-q)|_S).
]
Its two coefficient matrices have no common right kernel: (Bx=0\) implies (R_{SS}x=0) and then (Ax=x). Hence for any two distinct scalar parameters the corresponding right kernels are disjoint, and each has dimension ≥t. This proves `|S|≥2t`. The empty Z works via the constant vector. Under evaluational uniformity of rank ρ, any ρ−1 labels support the stated interpolation and their one-dimensional vanishing direction has no other zero. The same proof also applies to an effective label set after deleting any identically zero rows or columns of R: the corresponding rows or columns of (I-\operatorname{diag}(\kappa-q)R) are identity, so the nullity is unchanged.

## 3. Equality mechanism for later use

If `|S|=2t`, the kernels at any two distinct scalars have dimension exactly t and are complementary. The coefficient B is injective on each kernel, since a kernel vector killed by B would be in both. For a third distinct scalar, write a kernel vector as a sum of the two previous kernel components. Their B images are nonzero scalar multiples of one another, by the pencil equation. Both component projections of that third kernel are isomorphisms by disjointness and dimensions; hence B maps the two initial kernels onto the SAME t-dimensional space. Thus B has rank t, and A maps into the same space. The left kernel of B therefore equals the common left kernel. Every member z of that left kernel satisfies (z=z D R_{SS}), so lies in the row space of (R_{SS}), which also has dimension t. They coincide. In particular
[
               R_{SS} E R_{SS}=0,\qquad R_{SS} D R_{SS}=R_{SS}.     \tag{2}
]
This equality proof is elementary, uses three field values only, and avoids any use of singular-pencil canonical forms.

## Scope

For arbitrary P>2m, F875 still gives selective Hamming distance t where the i-th residue modulus is precisely `max(0,P_i−2m+1)` on its own actual pole (no C1073 short-lattice visibility needed; apply Sylvester to all individually low-residual corrections). But (1) is only the first residue level at exactly (P=2m); a higher jet needs further controls on the changed (R_0). No claim that a general high-pole arc descends to this threshold. The next equality application at (t=8) is separate, and depends on a distinct-head interpolation condition.
