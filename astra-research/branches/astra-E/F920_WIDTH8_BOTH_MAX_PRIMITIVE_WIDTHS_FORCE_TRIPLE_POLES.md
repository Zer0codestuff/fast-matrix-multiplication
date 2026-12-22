# F920. Width eight with both maximal primitive width supports forces triple poles

Private candidate quantitative theorem, all characteristics. In a saturated full \(\langle2,2,8\rangle\) Laurent arc, suppose BOTH complete primitive long width supports have their maximal permitted dimension three. Then
\[
                        P\ge 3m,\qquad P_i\ge 2m\ \text{for every }i .
\]
This covers deficient as well as full physical evaluations. It relies on the F915 uniform support cap, F916 universal fast-normal vanishing, and F918 truncated width Smith capacity. This is stronger than the conditional \(P\ge 2m+m/2\) one gets directly from F906 in the full-evaluation chart. Cases with smaller primitive supports are not claimed here.

## 1. Initial reference flags and fast error

By F918 §1 the pair of complete width modules modulo \(\epsilon^m\) are free direct summands of ranks three and three: in each Smith form the three zero exponents are followed only by exponents \(\ge m\). These summands are paired-orthogonal modulo \(\epsilon^m\) by F875. Over the local ring \(R/(\epsilon^m)\) extend one of them to a basis of the other's annihilator and then extend to the whole space; this frame lifts to an invertible integral width basis. Thus assume constant blocks
\[
 W=C_0\oplus N\oplus W_1,\qquad B_0=W_1^* ,
\]
where \(C_0,W_1\) both have dimension three. All long factors lie in their prescribed primary blocks modulo \(\epsilon^m\). Call C components in \(W_1\) and B components in \(C_0^*\) the opposite components; components in \(N\) and \(N^*\) are neutral. Initially opposite and neutral coefficients are \(O(\epsilon^m)\).

F916 says the intrinsic first normal error between \(C_0\) and \(W_1\) vanishes. By the characteristic-free tangent-to-Segre criterion F805/F905, apply one regular long-leg gauge supported on this particular fast width block, starting in order m, to cancel its order-m coefficient. The entire error is still \(O(\epsilon^m)\), while the fast block \(C_0\to W_1\) is \(O(\epsilon^{m+1})\). All original pole orders stay fixed throughout the subsequent **regular reference** changes. Temporary singular width changes below are only tests.

## 2. At a jet tie, the width-three cap makes the new residue a graph

Suppose the fast error is \(O(\epsilon^L)\) and both opposite coefficient arrays are \(O(\epsilon^n)\), where \(m\le n<L\) and \(n<2m\). Neutral coefficients are \(O(\epsilon^m)\). Use test width weights \(+s,0,-s\), \(s=n/2\) (ramify if needed). The gauged approximation has error order at least \(\min(m-s,L-2s)>0\): nonfast blocks lose at most s, and the fast block can lose \(2s\). Each long factor gains exactly s, and on normalizing its residue is its original primary coefficient plus, in the opposite block, the coefficient of order n there. Neutral coefficients do not appear in residue since \(m>s\). The complete new C width span projects ONTO \(C_0\); since its dimension is at most three by F915 on the genuine gauged arc, it is the graph of some \(f:C_0\to W_1\). Similarly the complete new B width span is the graph of \(g:B_0\to C_0^*\).

F875 orthogonality for this gauged arc gives \(g(b)c+b f(c)=0\) identically. Thus the original regular width gauge \(I-\epsilon^n f\) (extend f by zero off \(C_0\)) kills the entire nth opposite C coefficient and dually the entire nth opposite B coefficient. It is a genuine width symmetry of the target; its inverse is \(I+\epsilon^n f\). The neutral coefficient arrays are unchanged, and the error changes only at order \(m+n\ge2m\). In particular this raises opposite precision from n to \(n+1\) while preserving whatever fast-error precision was already established up to order \(2m\).

## 3. Turn the next fast coefficient into a first-normal coefficient

Suppose the reference fast block has order at least \(L\), \(m+1\le L<2m\). By §2 fill any missing opposite precision through order \(L-1\), making the opposite block \(O(\epsilon^L)\) while keeping the fast block \(O(\epsilon^L)\). Now test with width weight \(s=L-m\). Since \(s<m\) and \(2s<L\), the primitive supports of the normalized test factors are exactly \(C_0,B_0\) again (no opposite tie, no neutral residue). The test error order is at least \(m-s=2m-L>0\). If the fast block coefficient at order L is nonzero, its test order is exactly \(L-2s=m-s\), hence the test error actually has this order.

F916 on that genuine gauged arc says its first intrinsic normal block between these same residue supports is zero. The first-normal coefficient in the fast width block is exactly the normal class of the original order-L fast coefficient: the width gauge only shifted the order of this block. Thus that coefficient is a tangent long-leg direction. One regular long-leg change in the reference tape supported on the fast block and starting at order L cancels it, preserving opposite precision at least L, neutral precision m, and the overall error at least m. If the coefficient was already zero nothing is needed. This raises fast precision by one. Iterating §§2–3 gives fast error \(O(\epsilon^{2m})\) and opposite coefficients \(O(\epsilon^{2m})\) (apply the last graph step at \(n=2m-1\)); neutral coefficients stay \(O(\epsilon^m)\). This also works for \(m=1\), where only the initial cancellation and final graph step are needed.

## 4. Approach the width boundary and complete in the reference tape

For every rational \(s<m\) close to m, test again with \(+s,0,-s\). Each long factor gains exactly s by the reference jet precision, and the error is at least \(m-s\) (the two-order-loss block is at least \(2m-2s\)). F875 on the test tape then gives, on undoing the two factor normalizations, all reference physical long pair overlaps of order at least \(m+s\). The same fixed reference works for arbitrary such s, so the overlaps have order at least \(2m\). F875's individual scalar bound also gives \(P_i-2s\ge m-s\), hence \(P_i\ge2m\).

The reference split matrix remains \(F=I+O(\epsilon^m)\), and its complementary-factor contraction of \(F^{-1}-I\) is \(O(\epsilon^{2m})\): the linear part with the primitive supports is the canceled fast block, all neutral deviations have order at least m, and squared errors begin at \(2m\). With the previous overlap improvement, the full contracted inverse has order at least \(2m\). Apply F875's rank-one-short completion and Sylvester in the reference tape: its correction has scalar prefactor \(\epsilon^{m-P}\) times this inverse contraction. It would be a unit perturbation if \(P<3m\), contradictory to the \(3t\) rank cap of the completed split matrix. Thus \(P\ge3m\).

The geometry used to forbid a fast-normal coefficient always belongs to the actual test arc at that tested error order. We never assume one fixed original normalization is preserved after a short Borel or width torus specialization. The cap of three is essential to the two graph deductions at a tie; without both maximal primitive width dimensions, an expanded width support can replace that conclusion.
