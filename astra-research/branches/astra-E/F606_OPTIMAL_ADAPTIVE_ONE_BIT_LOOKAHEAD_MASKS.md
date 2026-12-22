# F606. Two-state exact lookahead MM, optimal in its matched adaptive catalogue

**New natural masked exponent log₂(3+√11)=2.65915387819…** on the exact same three legacy masks of F589–F602, beating the previously proved composite optimum 2.67205886550… by 0.01290498731… . The actual algorithm has only two states and one-bit lookahead reindexing at a call. A separate exact weighted certificate covers **all** eight per-axis lookahead choices adaptively, all full rank-seven gauges and classical branches, and also the old ordinary/4-way/Gray architectures from their original support states. It is an architecture-specific optimum for this masked family; it is not an omega improvement for unrestricted/dense matrix multiplication or a general sparse-rank lower bound.

## 1. Physical reindexing and the two-state rule

For each physical axis independently choose c_i∈{0,1}. If the first two bits of a current physical index are b₀,b₁, label its **block** by a=b₀ xor c_i b₁, while the actual within-block index is the full unchanged physical suffix beginning with b₁. This is a true bijection of index positions and applied consistently to the two factors sharing that axis. Inputs are permuted accordingly, ordinary exact block multiplication is applied, then output blocks are scattered back by inverse permutation and masked. Choice depends on support state; different children may choose their own permutations later because the parent passes ordinary suffix-indexed submatrices. There is no cross-branch alignment assumption. At one remaining bit use an ordinary mask-correct base stencil.

Call A the state with no incoming restriction on the three pairs (the original physical mask is still in effect for all adjacent digit pairs). It chooses lookahead on all axes. Pick a full rank-seven Strassen isotopy (ID 1 in F588 complete atlas, coefficients pinned in F606_LOOKAHEAD_PHYSICAL_EXACT.json) such that **one** term has support exactly the sole top symbol 00 in all three legs, while on every leg of the other six terms at least one top symbol is nonzero. This is an explicit ordinary 7-term tensor decomposition; no dummy leaves.

For each preferred leg marker p (A:00, B:10, C:11), when lookahead is on for both axes of the leg, the two physical current/next pairs coincide iff the algorithmic top pair is 00. If it is 00, suffix first-pair p must be excluded, otherwise the repeated marked pair would be illegal. If an algorithmic nonzero pair is supported, it makes the two physical pairs different and hence the union suffix mask has no incoming restriction. Thus six A children return to A, and the special term is one child in state B, which has all three incoming markers forbidden at the next physical digit (ordinary mask q=111). State B chooses **no lookahead** and the classical block stencil. Exactly two genuine digit triples have no marker, hence precisely two live children, each in state A. These are actual products, not cancelling branches. Thus

    [A_m]   [6  1] [A_(m−1)]
    [B_m] = [2  0] [B_(m−1)] ;

the PF base is 3+√11, strictly below all earlier exact recipe rates for this mask from F602. Positive finite base costs imply Theta(base^m) and the O(n²) local block handling remains lower order in exponent since base>4. Exact direct physical replay over arbitrary signed entries checks every returned masked entry at sizes 2..32 in both states.

## 2. Exact optimum for all adaptive one-lookahead full-stencil policies

For a leg with physical marker p, keep a subset P of the four possible physical first pairs, in addition to the fixed no-adjacent-markers language on the remaining digits. Choosing control bits c for the leg's two axes and an algorithmic top symbol a, the permitted next physical pairs form

    T_c(P,a)={b': a xor (c & b') in P and not (b'=p=a xor (c & b'))}.

Here c & b' is coordinatewise masking. Union T over the nonzero top support of a local factor, because original top/suffix coordinates derive from disjoint input variables. This is the exact suffix support, not an arbitrary state label. The three resulting P's are the child phase; if no physical triple (i,k,j) gives three allowed first pairs, the child tensor is identically zero at any positive remaining size and can be dropped. Otherwise it is nonzero at every positive size: choose that first triple and then a no-marker triple for each later physical bit. Thus a fixed one-bit masked base cost is positive in every priced phase; no false zeros from parity conventions. The formula treats terminal m=1 separately (there is no fictitious next bit after the word).

Starting P=(all,all,all), there are 2,397 reachable live states under any choices. At every such state allow all eight choices of per-axis c and every full rank-seven Q stencil plus classical. By F589's complete de Groote orbit support enumeration, all 1,197 patterns are covered. No behavior changes if a single gauge is chosen from the application-specific state, size or entire history, since the finite inequality below holds for every row independently.

Physical two-state policy fixes price lambda=3+√11 as above. F605 computes and pins a **positive exact weight for every reachable state** in Q(√11), scaled by 8 with largest integer coefficient only 51. The lookup was discovered numerically but there is no numerical step in the lower proof: independent F605_verify_lookahead_lower_exact.cpp regenerates all transitions and checks each inequality

    sum_{surviving terms} w_child >= (3+sqrt(11)) w_parent

over Q(√11). It verified exactly 22,953,672 inequalities (2,397 × 8 × 1,197), including 111,644 equalities, no violations and no unweighted live successor. Positive leaf initialization at every live state gives Omega(lambda^m), matching the 2-state physical upper witness. No arbitrary masked stencil assumption is made at the general P states: their allowed actions here are full rank7 or classical with projected zero factors only.

## 3. It remains optimum even after adjoining the F602 competitors

An ordinary previous-marker state q corresponds to P_q equal to all pairs unless q forbids the corresponding physical marker, when remove that marker. Exact table values for these states depend only on number of flags; scaled by 8:

    w_0=8,
    w_1=2 sqrt(11),
    w_2=−2+2 sqrt(11),
    w_3=−24+8 sqrt(11).

The union lower proof allows additional previous architecture actions **from these original physical q states**:
- An unconstrained-length cumulative Gray packet of F602 is an ordinary sequence of c=111 lookahead steps within its packet, then c=000 at the packet's last bit to retain the true original suffix marker state. At the final step its supported physical top pairs are precisely the Gray packet's terminal choices, and the no-lookahead recursion sends each factor to all possible first suffix pairs or to the complement of the marker exactly as F602's union flag. Thus every such packet factors through decisions already covered by the finite lower even with arbitrary gauges within the packet. When it ends at the entire word, use the actual terminal base rather than invent a lookahead bit.
- On the eight q states allow **arbitrary masked dyadic local exact stencils** in the fixed original bit partition (F590). Re-evaluate the exact 7/6/4/2 projection histogram constraints with these new Q(√11) weights. The only violating profiles would occur at a one-marker state and consist of four empty-flag terms and two double-flag terms; these two share singleton factors on two legs, merge, and contradict rank six. The check is F606_verify_lookahead_physical_and_extensions.py; no broader local arbitrary decomposition is claimed in general lookahead P masks.
- On these same q states allow every two-bit permuted hierarchy of F595. Re-evaluate all 132,378,624 outer-permutation combinations with optimal independent inner choices in Q(√11) using F606_exact_stride2_at_lookahead_price.cpp; every minimum is strictly above lambda²w_q. See exact log. No larger arbitrary permutations/4×4 custom stencils in general P states are covered.

Any finite mixture of these choices therefore obeys the same weighted induction. This upper result not only improves the prior architecture's proved optimum but obtains a new proved optimum in the enlarged union just specified. A hypothetical algorithm that erases unnecessary products via a wholly different masked local decomposition at a general P state could improve further; this theorem does not rule it out.

## Reproduction and limits

- Physical replay F606_verify_lookahead_physical_and_extensions.py evaluates 2,728 signed-masked outputs over Q by actual recursive index permutations and checks every child input respects its declared masks; SHA for its JSON can be found with the neighboring verifier logs. Every n=2^m may be handled by the same two states, not by precomputed huge packet prefixes.
- Exact lower F605_LOOKAHEAD_WEIGHTS_INTEGER.tsv, generated by solving equalities for one row at each state (all positive). F605_verify_lookahead_lower_exact.cpp is independent of the exploratory floating minimization and does not assume those rows dominate; it checks every action from the original support atlas.
- Finite rates are within a physical paid template catalogue as before. No claim about unrestricted sparse MM/rank, generalized arbitrary bit reorderings, multiple lookahead bits, or public priority.
