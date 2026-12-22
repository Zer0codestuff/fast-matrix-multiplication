# F902. A constant separating width frame cannot preserve the first normal at the double pole

Private criterion for any saturated full \(\langle2,2,t\rangle\) arc in any characteristic. Let \(P=2m\). Suppose there is one constant physical width subspace \(W_0\subset W\) containing all primitive C width components, and annihilated by all primitive B width components. Suppose moreover the first intrinsic normal operator \(B_m\in H^0(D,O_D(2,2)\otimes\operatorname{End} W)\) preserves \(W_0\) everywhere on D. **Then the arc is impossible.**

In particular the double-pole boundary is impossible if the original paired Quot has a constant normalized saturated width kernel on either side, e.g. if the actual special Quot of the arc is width-torus-fixed. Unlike an arbitrary torus specialization argument, this criterion does not assume the pole/error orders survive a move to a fixed Quot point. It also applies whenever the generic primitive C evaluation spans the entire half-width of a constant width subspace, even if the remaining kernel ideals or divisor are nontrivial.

## 1. Remove the first error block by an actual regular long-leg basis change

Fix a width complement \(W=W_0\oplus W_1\). Write the actual tensor as \(M+\epsilon^m E+O(\epsilon^{m+1})\). Its first physical error block from \(W_0\) to \(W_1\) has zero normal variation, by the assumed preservation. The intrinsic normal map on each width block is exactly F805's tensor product of the two projections \(\operatorname{Mat}_2\to H^0(P^1,O(2))\), each with scalar kernel. Thus its kernel consists precisely of the sum of the two physical long basis-change directions, in every characteristic. In particular this **particular width block** of E can be canceled by infinitesimal long-leg changes supported in the corresponding width block; exponentiate only to \(I+\epsilon^m X\), respectively \(I+\epsilon^m Y\), which are regular units and have the specified effect on the first-order error. As F805 notes, no short-leg tangent adjustment is needed for this. They leave all primitive residue supports and original pole orders unchanged. After the change,
\[
           (T-M)_{W_0\to W_1}=O(\epsilon^{m+1}),
     \qquad T-M=O(\epsilon^m)
\]
on the other width blocks.

For clarity, the width arrow here is the one in \(C\otimes B\) viewed as a matrix from the long input to the long output width; conjugation by a width change acts on these matrices. Since B width vectors are covectors, factor transformations are inverse there. The corresponding orientation of the two long-leg infinitesimal generators follows from precisely this matrix convention.

## 2. A small singular width change now lowers poles without lowering error order

Base change \(\epsilon=\delta^3\). On \(W_0\) multiply by \(\delta\), and on \(W_1\) multiply by \(\delta^{-1}\), using the compensating long input action so the exact native tensor is unchanged. Every primitive C factor gains one order: its old residue lies on \(W_0\), while every offending component on \(W_1\) previously had order at least 3. Every primitive B factor likewise gains one order because all its residue components annihilate \(W_0\). Renormalize all primitive factors, hence each scalar pole decreases by two. The new maximum is \(6m-2\).

The ONLY width error block that loses order under this change is \(W_0\to W_1\), losing two. But it was raised to order \(3(m+1)\), so it stays above \(3m\). All others have order at least \(3m\) and cannot lose any. The new approximating arc still has error of order at least \(3m\), with length \(3t\). This contradicts F875's double-pole necessity \(P\ge2(3m)\). The construction explains the use of a tiny width move: it isolates an actual first-order vanishing and charges all higher errors, not an informal conjugation of series.

## 3. Why constant Quot saturation gives these hypotheses

For the normalized actual special left width kernel \(S_L\), if \(S_L^{sat}\) is the same constant width subspace \(W_0\) on D, all primitive C width vectors lie in it. Indeed for any generic rank-one short center \(u\otimes v\), the native Koszul cokernel of an individual primitive wedge is proportional to the physical evaluation \(C_i^0(u)\); the exterior multiplier is nonzero for generic \(u,v\) (as in F875 / F889). That actual individual term image lies in the flat limiting image sheaf, since the DVR quotient is torsion-free. Varying u yields the claim for both physical components. The same argument in the paired orientation and the generic annihilator identification of F747 gives all primitive B width vectors in \(W_0^\perp\). First normal preservation of \(S_L\) follows from the actual monic width action as in F804/F884. It also preserves its saturated hull: over the generic point of D the hull has the same span, and the normal map has regular coefficients. Hence it preserves the constant \(W_0\) globally.

A width-torus-fixed special Quot has \(S_L\) split as coordinate ideals and its saturated span is literally constant. More generally, suppose the evaluation span of \(C_i^0(u)\), for a generic u, fills the same fixed subspace of dimension \(t/2\) as u varies (e.g. all primitive C width vectors together span a half-width and their generic physical evaluations have that full dimension). The normalized kernel has rank \(t/2\), so its saturated span must equal that same constant subspace. Apply the criterion. The swapped statement using B is identical.

In particular any boundary arc with primitive width constituents filling a half-width GENERICALLY under single physical evaluation must genuinely move its other geometry or be impossible. This does not yet eliminate arcs whose saturated kernel moves, or where the physical evaluation only spans a proper subspace of the full primitive width span.
