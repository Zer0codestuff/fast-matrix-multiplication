# F806. Curvilinear Ext jets pin the two native first-order shifts

Private exact necessary condition in the final width-eight paired curvilinear chart. It does NOT exclude it. Unlike F804 §3, the same-side assertion below does not require the uniform graph hypothesis of F802.

Use F804's size-t native monic pivot, keeping full high labels, and its S-reflexive lattices \(M,N\subset S^t\) (the second in the dual), \(S=k[[x,y,\epsilon]],A=S/(\epsilon)\). They are saturated, mutually orthogonal and stable under \(B,B^T\). Thus they are stable under \(B/\epsilon\) and its transpose by saturation. By F801 + F760/C1013 their actual reductions in separated active coordinates have one major (g), one high curvilinear ideal \(J\) of length four, and two full A slots, on each side. Their native first-order spectral matrices \(B_1\), \(B_1^T\) act on these reductions. As in F804 §2 the major row has no other active entries since its sections into the (4,4) divisor ideal are sections of \(O(-2,-2)\). Denote the major and high diagonal entries by \(\lambda_M,\lambda_H\) on the chosen side.

## 1. A two-layer Ext module

Take the left orientation; the right is the same proof with T-transpose. Let \(E=\operatorname{Ext}^1_S(M,S)\), a finite-length S-module: M is reflexive over regular dimension three, hence has projective dimension≤1 and is free in codimension≤2. Universal coefficients for the ε-flat M give
\[
  E/\epsilon E=\operatorname{Ext}^1_A(M_0,A)
      =\operatorname{Ext}^1_A(J,A),\qquad
  0\longrightarrow M^*/\epsilon\longrightarrow M_0^*
                 \longrightarrow E[\epsilon]\longrightarrow0.
\]
The three other A-ideals in \(M_0\) are abstractly free. The curvilinear J is complete intersection \((x^4,y)\) or \((x,y^4)\). From its two-element Koszul resolution, \(\operatorname{Ext}^1_A(J,A)\simeq A/J\), length4, with the natural multiplication actions. On the other hand \(M_0^*\cong A^4\) under inverse-ideal multiplication coordinates. Ambient coordinate functionals on S^t lift the unrestricted functionals on both full labels and on the high J label (J has divisorial hull A). Thus \(E[\epsilon]\) is cyclic, from the sole major coordinate. Its vector-space length equals that of \(E/\epsilon E\) by the kernel-cokernel equality for ε on a finite module.

It follows that \(E\simeq S/\mathfrak a\) is cyclic over S by Nakayama, and the ideal \((\mathfrak a+(\epsilon))/(\epsilon)\) is literally J. If \(J=(x^4,y)\), then \(\mathfrak a\) contains \(y+\epsilon h\), so y annihilates \(E[\epsilon]\). That ε-kernel is cyclic over \(k[[x]]\) and length4, hence its annihilator over A is also exactly J. The other orientation swaps x and y. No equality of the ε-exponents of its cyclic summands over the parameter DVR is needed. As an additional consequence E has embedding dimension≤2 and type one: a lift of the linear generator gives coefficient elimination, and the socle is the socle of the curvilinear ε-kernel. Thus its Artin algebra is a complete intersection in that two-variable regular ring.

## 2. Compare the induced eigenvalue actions, not the entire tangent pencils

The S-linear endomorphism \(B/\epsilon\) of M induces by functorial duality an endomorphism on E. Because E is cyclic it acts as multiplication by a scalar \(\phi\in S/\mathfrak a\). On E/εE as above, the induced action is multiplication by the high diagonal λ_H: free ideal summands have no Ext¹ on A, so only the J→J component contributes. On E[ε], it is multiplication by the major diagonal λ_M, since only that inverse-ideal coordinate survives the functional quotient. Both ε layers have exactly the same annihilator J and the scalar multiplication by φ is the same A-multiplier modulo J. Therefore
\[
                    \lambda_H-\lambda_M\in J .
\]
Each diagonal is a global section of \(O_D(2,2)\) in the native first variation. Restricting to the ruling supporting the curvilinear scheme, its restriction has degree≤2 and has zero four-jet at p0. It vanishes identically on that ruling. The corresponding right pair has the same condition along its own curvilinear ruling, which may be the other one.

## 3. The two sides also collide at the point

For clarity this part needs only the earlier scalar equality at p0 and applies even when the two curvilinear rulings differ. Suppose \(\lambda_M^L(p_0)\ne\lambda_M^R(p_0)\). The endomorphism \(B/\epsilon\) of the full \(S^t\) splits via Hensel-factorization projectors into free summands over the distinct residue eigenvalue clusters of its characteristic polynomial. These polynomial projectors preserve M, and their transposes split N dually. On the left active \(A^4\), the rank of the λ-projector equals the algebraic multiplicity of λ in its mod-maximal action, and the dimension of its image on the two full coordinate rays equals the multiplicity on the full-coordinate subspace. The difference is the number of copies of λ among the two proper diagonal entries (the induced proper 2×2 block is triangular by the major-row vanishing). The same count applies to N with the right transpose.

For the cluster λ of the left proper entries, the right count of proper entries is zero under the supposed difference. Therefore the N-cluster has as many independent unit coordinate generators modulo the maximal ideal as its rank. Lift a full such set; it spans an ambient free direct summand, and equals the N-cluster by saturation and equal rank. Its exact annihilator on this cluster is then free. In every other cluster the M-cluster has zero proper entries and is an ambient direct summand by the same reasoning. This would make all M free, contrary to its nonprincipal curvilinear summand modulo ε. Thus all four major/high scalar eigenvalues agree at p0. This local equality does not claim that the two opposite major sections agree globally without F804's uniform hypothesis.
