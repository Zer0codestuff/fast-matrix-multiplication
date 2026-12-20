# A three-tag strip obstruction for eight or nine independent diagonals

Let U=F₂⁴, V=F₂⁵, M=U⊗V. Let L'≤M have codimension w, where w=8 or 9. Suppose w high rectangles (a,u;v,b) have these properties:

1. All their clean tags u⊗v belong to the same three-dimensional rank-one-generated T⊂L', and the high diagonal classes [a⊗v]=[u⊗b] are a basis of M/L'.
2. For every high, the sum of its other two wrong cells a⊗b+(a+u)⊗(b+v) belongs to L'.

The second property can equivalently be read from the equality of the two diagonal classes and containment of the clean tag, using expansion, so is no extra hypothesis. This configuration is impossible, with no assumption that the two other palettes project injectively.

Indeed, both supports of T have dimension three. Column support ≤2 would give at most 4·2−3=5 dimensions for the first diagonal image; row support ≤2 would give at most 5·2−3=7 for the second. Thus the only nonzero rank-one tags of T are three matched (u_i,v_i), with both triples independent. Each tag supplies at most three independent diagonals in U⊗v_i because its own nonzero tag is killed. Thus there are three groups of three if w=9, and two groups of three and one group of two if w=8.

Let V1=span(v_i), N=U⊗V1; its image in M/L' is the full quotient. Inside N/T there are three separate 3D summands
   N_i = (U/span(u_i)) ⊗ span(v_i).
The image J=(L'∩N)/T has dimension 9−w. The three diagonals within a triple group are independent in their N_i and hence fill that summand. Project physical B to the two-dimensional quotient V/V1. In a triple group i, choose a nonempty subset R of its three highs with sum of projected b factors zero (such a subset always exists over F₂ because there are three vectors in dimension two, even allowing zero/repeat). Put d_i = sum of their actual b factors, lying in V1. Summing property 2 and expanding gives
   sum_{h∈R}(a_h⊗v_i) + u_i⊗d_i   ∈ L'
after deleting the multiples of u_i⊗v_i already in T. This sum is in N, so has class in J. It cannot be zero in N/T: comparing any other column k would imply d_{i,k}u_i∈span(u_k), so d_{i,k}=0 for every k≠i. The first term would then sum to zero in N_i, contradicting independence of the group's diagonals. Thus a triple group requires a nonzero class in J. This immediately excludes w=9.

If w=8, the two triple groups i,j must each produce the unique nonzero class in J. In the remaining (double) summand k, equality of these two classes says
   d_{i,k}u_i+d_{j,k}u_j ∈ span(u_k).
Independence of the three clean row tags forces both coefficients zero. Hence the nonzero class in J has zero component in this double summand and lies in the sum of the two full triple summands. But these two summands were spanned by six of the independent high diagonals, so their independence modulo J would be violated. This excludes w=8.

## Applications

- One orthogonal d18, clean palette dimension three: L'=L of dimension eleven, all nine diagonals are unchanged by its orthogonal ghost (normalize to E01 with the clean test P10). Its two other wrong cells add modulo L to the sum of the two equal ghost corrections, i.e. zero. This supplies a shorter independent proof of D319.
- Two mixed d18 (22,0,2,8), clean palette dimension three: use D306, whose normalized mixed slots share the missing clean color. L'=L+span(T_g) of dimension twelve, where T_g is the trace/identity difference of the two mixed slots. The eight highs' raw diagonals agree modulo this enlarged L', since each ghost correction changes a diagonal only by a component of the normalized anchor's physical diagonal (either T_g or zero). Their classes are independent there by the ten projected non-low slots' independence in D273 and the fact their unique wrong cancellation among the two mixed terms yields I⊗[T_g]. The two affected raw wrong cells sum modulo L to ε T_g and so lie together in L'. Thus the three-dimensional clean palette case is excluded completely, including both strip intersection dimensions and every twist rank; supersedes the scoped twist argument D326.
- Three-orthogonal d18: after quotient by L+span(x), all high raw wrong cells belong to this physical strip; any three-dimensional actual high wrong span would therefore be a clean palette for this lemma with w=9, excluded. This gives a direct independent proof of the dimensional reduction used in D308/D315, without invoking D304 for that substep.

The remaining d18 two-mixed placements are clean 4 with affected 3,4, or clean 5 with affected 3,3. There is still no claim for d≥19 generally or for unrestricted binary rank.
