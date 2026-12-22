# F671. Incidence multiplication on independent sets of a path

Target: arbitrary interval-entry A,B on the poset of independent subsets of the m-vertex path, ordered by ordinary inclusion. Equivalently bitmasks with no consecutive 1, i⊆k⊆j, and target output C_{ij}=Σ_k A_{ik}B_{kj}. This is the inclusion poset on Fibonacci-cube vertices, not a zigzag ideal-lattice order. Its matrix side N=F_{m+2}=Θ(φ^m). Statement is exact over every field using the all-field rectangular upper of Amanov–van den Berg–Zuiddam arXiv:2610.30054, with arbitrary positive exponent slack. No assertion against arbitrary incidence or unmasked algorithms.

## States and legal padding
Use natural left-to-right bit order. Free state F permits an independent suffix j of either first bit; blocked state B requires first bit 0 (previous j ended with 1). Since i⊆k⊆j, only j needs the independence check. In B the only possible first chain triple is 000, leaving next state F. In F the native suffix state is F after 000, and B after 001, 011,111.

Native dispatches (one-bit full boxes):
- K: 000 singleton to F, rectangle {0}×{0,1}×{1} to B, singleton111 to B.
- I: 000 singleton to F, singleton001 to B, rectangle {0,1}×{1}×{1} to B.

Promoted dispatch P additionally:
- group 000 and 001 into the rectangle {0}×{0}×{0,1}; give it the larger free suffix F;
- rectangle {0,1}×{1}×{1} uses native B.
In the first group the j-bit=1 branch omits suffixes beginning 1 by the original physical B zero mask and C projection. The A prefix is (0,0), restricting it to legal free suffix inputs; no dependence on j from that leg. This is simply one exact bilinear evaluation on a larger masked tensor followed by an explicit projection of independent interval variables; no cross-state/cross-leaf cancellation assumption. In any recursive path, previously imposed zeros/outputs are inherited, a composition of zero padding and projection. Thus final independent dense leaves, masked in each physical axis pair, cover exactly the desired physical chain monomials once. The proof uses the native separation of the two first-bit live groups, not a numerical equivalence. The replay verifies 738 fixed sequences on both starting states and 42,003 exact chain coefficients, including the promoted prefix projection.

## Full rectangular backend and optimal policy for this finite palette
Apply F670 with F668's three-axis dual Q_G. For u∈Q_G let x=2^−u_I,y=2^−u_K,z=2^−u_J. Moment state matrices, rows (F,B), are respectively
 P=[[2z,2x],[1,0]],
 K=[[1,1+2y],[1,0]],
 I=[[1,1+2x],[1,0]].
Each is of form [[a,b],[1,0]]. The controlled pressure for fixed u is exactly r(u)=min of their three Perron roots. For h=(r,1) all rows give at least r h and one achieves equality in F, and B's common row achieves equality. Both states can be forced by taking an available positive-mass child within two steps, so the worst-start rate applies to native start F. F670 upper suffices even without equality of the actual dense exponent and G.

For simple strictness let R=(1+sqrt13)/2. Native I/K price is strictly below R unless x=y=1. In that case u_I=u_K=0, and Q_G forces u_J=1. Then P has a=1,b=2 and Perron root 2<R. Compactness gives strict separation. For an explicit numerical factor, prove each u has an allowed (a,b) with a·(449/200)+b≤(449/200)^2. Each lhs is convex at fixed radial scale of u on a simplex triangle, and the same radial lower enclosure and integer interval power estimates as F668 give a 93-node exact cover. Certificate file F671_FIBONACCI_INCIDENCE_EXACT.json SHA 490bad4d569560acb0d4947ef3165d05749e9ae22272b0c394f97f9b45d8bf38. Therefore for every ε>0 arithmetic time O((2.245+ε)^m) on the masked problem, in particular O(N^1.681).

## Fair lower control and its boundary
For any adaptive one-bit physical-box dispatch in natural bit order that preserves the exact native suffix state of every child (no mixing F/B residual languages in one child), use u=e_J. This belongs to the actual exact dense oracle from a flattening over any field. State-homogeneous boxes at F fix the j-bit, so their moment at e_J is at least their number of live first-bit chains, also if they include invalid hole cells along I/K. Thus every such action from F costs at least a=1 to F and b=3 to B, and B costs at least 1 to F. The forced matrix [[1,3],[1,0]] has exact growth R=(1+sqrt13)/2; singleton routing shows this baseline is attained, even with no fast dense backend. In side N the baseline exponent is log_φ R~1.73336. This is an exponential improvement over all native-suffix 1-bit partitions under *any* dense backend. It is not a lower bound against all padding (our positive uses a particular padding across unequal states), different bit orders, multi-bit calls, integration across physical partitions, or unrestricted bilinear algorithms. Literature scan found ordinary incidence algebra definitions and no direct fast multiplication of arbitrary interval data on this path-independent-set inclusion poset; priority is not claimed.
