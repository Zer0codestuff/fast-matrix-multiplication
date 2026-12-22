# C983 — F747 equality at width six: actual split kernels and local defect constraints

Internal probe; **does not exclude** border rank 18 at ⟨2,2,6⟩. Assumes the paired Quot setup and numerical conclusions of audited F747 (C982). This checks how far the punctual Ext line can go without introducing the varying individual term geometry. Not an improvement to the reported bound.

## 1. Both kernels in the normalized quotient must split

Write \(S_L,S_R\subset \mathcal O_D^6\) for the actual kernels of the normalized left/right quotients \(E_L,E_R\). Equality t=6 in F747 forces c1(E_L)=c1(E_R)=(3,3), c2(S_L^*)=c2(S_R^*)=0, and the length of each \(S^{**}/S\) is zero. Thus both kernels are bundles, not merely saturated into their own reflexive hulls. Both duals are generically globally generated.

If a generically globally generated bundle P on \(D=\mathbb P^1\times\mathbb P^1\) has c1=(a,b) with a,b>0 and c2=0, then \(P=\mathcal O(a,b)\oplus\mathcal O^{\operatorname{rk}P-1}\). Indeed saturate any section nonzero at a generic point to an effective line O(A), with quotient torsion-free generically generated. Its reflexive hull has effective determinant B, c2≥0 (F747 induction), and
\[
  0=c_2(P)=c_2(Q^{**})+\operatorname{length}(Q^{**}/Q)+A\cdot B.
\]
Thus Q is locally free, c2(Q)=0, A·B=0. Nonnegative bidegrees and a,b>0 force A=0 or B=0. In B=0 case Q is trivial by a generically invertible set of sections and the nonzero constant determinant. In the other case induct on Q. The extensions split by \(H^1(O(a,b))=H^1(O(-a,-b))=H^1(O)=0\), by Künneth over any field. Therefore
\[
                         S_L,S_R\simeq O_D^2\oplus O_D(-3,-3).
\]

The paired duality of F747 gives \(S_R=S_L^\perp\) on the generic point of D in the two constant width spaces paired by the multiplication tensor. Let \(U_L,U_R\) be their fixed 2-dimensional constant summands. They annihilate one another; the moving direction of S_L lies in the constant 2-dimensional space \(U_R^\perp/U_L\), and similarly on the right in its dual. Thus the moving direction is given by two independent sections f,g of O(3,3), up to a constant change of basis unless the direction is in fact constant. The right coprime pencil is proportional to the perpendicular rotation \((-g,f)\); their common divisorial gcd agrees up to scalar because F747 proves equal torsion divisors. These constraints do not alone exclude t=6.

## 2. Punctual Ext and the no-divisor case

At a closed point of D the total local dimension is four. The crucial extra equality hypothesis is that both actual S are locally free on D. An actual quotient \(E_L\) of the trivial bundle by S_L therefore has depth≥1 at a closed point of D, even when it has divisorial torsion. Consequently H_0 over the special threefold has depth≥2 at that point, and the total H has depth≥3 (ε regular and the flat fiber identity). Auslander–Buchsbaum now gives pd(H)≤1 **even at closed points**, so no Ext² of H to track there. The same UC sequence as in F747 §3 applies verbatim; M=Ext¹(H) need no longer have finite length there. Since the original S inside the unnormalized cokernel is locally free on D, \(\operatorname{Ext}^1_{X_0}(S,O_{X_0})\) is locally free on D, so the normalized right torsion is exactly M[ε] after the indicated twists, even at closed points.

In the case f,g have no common divisor, their common zero scheme Z is a complete intersection of length 18. Then \(E_L,E_R\) each has form \(O^2\oplus I_Z(3,3)\) up to the fixed rulings; in particular each is torsion-free. The special identity \(M[\varepsilon]=0\) implies M is flat over the DVR. Its special fiber is \(i_*\operatorname{Ext}^1_D(D_L,N_D)\), locally cyclic on Z. (Derived dual along a regular divisor gives Ext² on the threefold = Ext¹ on D with normal twist.) On the generic fiber, M is the sum of the length-one defects of Q/O at each of the 18 term centers, counted with multiplicity. On a closed-point chart M is cyclic by Nakayama because its special fiber is cyclic. Thus its annihilator defines a finite flat length-18 center scheme near this fiber, with scheme-theoretic special fiber Z. The local CI model presents no contradiction: a free resolution by a regular triple for a cyclic Ext sheaf is consistent with the singular term-image modules, and isolated CI points can deform into 18 generic term centers.

With common divisor Γ of degree (a,b), write f,g as Γ times a primitive pair of degree (3−a,3−b). Its residual Z has length \(2(3-a)(3-b)\). The corresponding normalized quotient torsion is \(O_\Gamma(a-3,b-3)\); the unnormalized right M[ε] is \(O_\Gamma(a-4,b-1)\). M/εM is \(O_{V(f,g)}(2,5)\). Their Hilbert polynomials along the diagonal differ by the constant
\[
             [6(a+b)-2ab]+2(3-a)(3-b)=18.
\]
Therefore the basic global Hilbert length identity is still compatible with the 18 generic centers for every allowed Γ, not a numerology exclusion. Positive-dimensional ε-torsion cannot be discarded.

## 3. Individual normalized term residue constraint

At \(p=(u,v)\in D\) evaluate the left cokernel line via the projection \(\Lambda^2 Q_p\to \Lambda^2((U/u)\otimes V)\) and evaluation of the U* leg at u. An individual **projectivized limiting term** with coordinates \((a_i^0,b_i^0,c_i^0)\) has image, generically in p, the width vector \(c_i^0(u)\) times that line. Indeed \(a_i^0\notin u\otimes V\) for generic u, so its projected wedge has nonzero image in the 1-dimensional \(\Lambda^2((U/u)\otimes V)\). This individual term-image sheaf lies in H_0 by flatness of the Quot and the normalized generic inclusion. Hence \(c_i^0(u)\in S_L(u,v)\) for all generic p. If f:g depends nontrivially on v then \(\bigcap_{v\text{ generic}}S_L(u,v)=U_L\) at generic u, so **every** \(c_i^0\) lies in \(U^*\otimes U_L\), a 4-dimensional subspace of the 12-dimensional output leg. Similarly nontrivial dependence on u forces all \(b_i^0\in V^*\otimes U_R\). For the coprime case with nonzero degree (3,3), the pencil must depend on both rulings: a pencil pulled back from a ruler would, after removing common divisors, have degree zero on the other ruler.

This is not a conciseness contradiction: the flat limit of a span may include derivatives outside the span of the individual projective limits. Similarly, no assumption of independence of the limiting rank-one directions was made. To resolve t=6 by this route one needs a restriction on such confluent directions, not only Chern classes, center flatness, or assertions about the supports of reduced special factors.
