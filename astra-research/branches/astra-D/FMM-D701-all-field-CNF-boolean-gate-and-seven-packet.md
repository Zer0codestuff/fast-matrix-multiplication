# D701 · All-field coded-corridor core and near-maximal packet arity

Private theorem proof. For every fixed finite field K, connectivity at a prescribed level in the standard physical matrix multiplication symmetry quotient, and reachability of a first reducing packet, are PSPACE-complete on ordinary explicit N-square MM schemes under arbitrary refactors of packets of size at most
    k = floor(c_K N² / ceil(log2(N+1)))
for a sufficiently small c_K>0. The first predicate about reductions can be the usual shared-factor rule or existence of a ≤k exact reducing packet; the positive terminal move is one 2→1 merge. This extends D699 (F2 only) and its O(S+k) core via a 2-row Boolean gate; upper/lower bounds for multiplication rank or exponent are not claimed. The positive route now includes some 7→7 packets, not only 2→2. An integral ternary fiber version of the core is also valid, with the distinct exterior resource bound of D700, not the finite-field log bound.

## 1. Boolean gate inside the same anchored matrix chart

Start from the signed D700 CNF chart; variable p is its latent master and d its original variable Y column. Attach to it two private latent indices p',q, private outer column d', and private outer rows r,r'. Number the three local latent columns/rows as (p,p',q), and set
    Y on (d,d'):
        p    (x,1)
        p'   (0,z)
        q    (1,1)
    X on (p,p',q):
        r    (w,1,0)
        r'   (-1,1,w').
Here x is the original master star, and z,w,w' are the new stars. Set all four tail cells on (r,r')×(d,d') to zero. Their exact equations are
    wx=0,    w+z=0,
    −x+w'=0,    −1+z+w'=0.
They give w'=x, z=1−x, w=x−1 and x(x−1)=0. Thus any completion over any field, including Q, has x=0 or 1, with unique gate values for that x. Conversely both Boolean values satisfy the chart. The gate introduces only constant size/support per variable.

Cross tails: each original tie row a_L has s_L at master p and 1 at the occurrence, so its new d' tail is the fixed s_L. Clause-witness rows see none of p,p',q and hence zero in d'; other variable gates and tie rows have disjoint support from this one. Within old d, new rows r,r' are the four displayed constraints. Old test columns c_C contain no gate latent coefficient. Thus all unspecified tails stay zero and no new constraints on signs or master assignments are hidden. The master diagonal projection of Y difference remains exactly the old one: a p row is restricted to its own d in that submatrix, with optional fixed 1 only in a d' column not selected. D699's Hamming readback and code corridor apply without any alphabet inference from ambient coefficients.

For the first-reduction variant attach this gate to all variables **except u**. The private selectors q_i are Boolean, and if the designated edge cannot reverse their implications force q_i=0. The only clause containing u is (u∨q_1∨q_2∨q_3), whose witness condition over any field forces the false bit of u to be zero when every q_i is false, so u=1 in every negative readback without needing its own Boolean gate. When there is a reversed frozen codeword, an allowed positive path sets its selector and then chooses u=0. Leaving this master unchanged preserves exactly the C885 private probe hookup to its sole positive occurrence. As throughout the signed CNF proof, each clause occurrence has its own d_v variable column and a distinct variable within its clause, so each witnessed false bit is tested individually; there is no cancellation between false literals.

## 2. Positive high-degree switch is a constant packet after exposure

For a legal Boolean bit step, first switch every affected clause witness away from the toggled variable, using the original signed OR-witness shears. On the active e0 bank and the corresponding orientation mask bank sharing d, perform all the usual signed master exposures
    A_p <- A_p - s_L A_L
in each bank, with B_L <- B_L+s_L B_p (active) and C_L <- C_L+s_L C_p (mask) as the counterupdates. Apply these same basis maps to the *old* and *new* canonical schemes. The difference of the transformed schemes is supported on just the three active slots p,p',q and the four mask slots for x,z,w,w'. Indeed:
- A_L has unchanged witness zero for every occurrence of the toggled variable. B_L+s_L B_p has constant d-coordinate (1+s_L)/2, constant d'-coordinate s_L, and otherwise only the fixed latent and local clause-test coordinates.
- In the orientation mask bank the nonmaster updated decoder at e0 has the negative of that same constant false-bit combination; the basis-mask entries and shared d are fixed. Their A factors do not change.
- All other gates, variables, and witness masks are untouched. Only the displayed gate values depend on x beyond the master/occurrence false-bit changes.
The same reasoning applies to a variable of degree zero with no exposures. Full schemes represent the identical mask tensor, so the seven changed terms can be replaced simultaneously by the corresponding seven new ones. Reverse the exposures at the new assignment and choose desired witnesses. All terms are nonzero and the masks/active banks keep their exact anchor class structure in the canonical charts. Across exposures, only the master A is changed in its active and orientation banks; each bank remains a basis on its own compressed support. Mask decoder classes modulo e0 remain independent throughout. Hence simultaneous replacement does not require duplicate tensor slots or zeros. Every operation is integral and ternary in the displayed signed lift: the extra d' coordinate is constant s_L and overlaps none of the old nonmaster support; the private gate row coefficients of each master are already in {-1,0,1}. This is valid for *all* fixed finite fields by reduction of the exact signed positive paths, but for the lower bound the gate itself, not finite-field reduction, is what constrains all readbacks.

## 3. Big arity and external checks

Follow D699's code distance, sizing, notion of literal packet, and C887's all-fixed-finite-field coating and quotient guards. The gate adds O(S+k) total support and dimensions; the all-field exterior budget remains O_K(k log N). Increase the fixed N floor so k≥7. The code check family is still binary as a satisfiability encoding, which is enforced intrinsically by this gate in each K rather than presupposed of any state. Trigger u remains read back only by the negative-source implication and C885 gap; adding private test columns to other masters does not mix its d_u with other rows. The choice of source lifted positive path uses k-bounded refactors just as required. Finite-state membership unchanged. This provides a direct over-Q negative readback alternative for D700 if one accepts positive 7-product moves; the original two-product D700 proof used the odd projector normalization and does not rely on this gate.

Replay: audit_D701_boolean_gate.py exhausts the four-star local gate on eight small prime fields and verifies the entire signed tensor at each exposure and the seven-term subpacket itself at degrees 0,1,3,8,19,43. D699 general CNF/free-witness audit was done independently by branch C. Nothing published.
