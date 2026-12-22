# A1729 — The three new reciprocal 14-product cores have exact rank 14

Scope: in the exact 153-product six-square reciprocal seed at all t_i=1, A1726's static one-plus catalogue leaves three compact 14-product targets in cyclic formats 10×8×6. These three subtotals have exact ordinary rank **14** over the algebraic closure of Q. No rank-13 replacement of any of them exists, even outside the accessible flip orbit. The 14 upper comes from the explicit formula; the conclusion does not give a rank lower bound for full six-square multiplication.

## Physical reconstruction and two forced reservations

Each 14-term subtotal is the sum of two seven-term blocks on disjoint first-mode spans of dimension 5 and disjoint second-mode spans of dimension 4, with third-mode spans of dimension 5 meeting in dimension 4. In each block use A-basis (x,p,q,a,F), B-basis (y,z,b,G), and common C-basis (c,l,d,u) together with its one outside ray. The literal seven terms sum to
```
E + a b u + F G(l+d) + (p−q+εF) z o,       ε=±1,
E=x y(c+l)+p(b−z)(c+l+d)+(a−p)(b−z−y)c+q z d.
```
The two outside rays o,o' are independent modulo the common four-space. The primed block coordinates satisfy ((c',l',d',u')=\sigma(d,u,c,l)) where σ=±1 as checked physically. A1728 verifies all coordinate bases, the actual equality of each 14-slot subtotal before and after the reciprocal transfers, packet membership, and both signs. The three pairs of outside slots are (9,6), (10,7), (11,8).

Suppose the subtotal has rank≤13. Choose the two C functionals that isolate the respective outside rays and annihilate the common span. Their prescribed paired slices (D_0,D_1) are the two rank-one ((p-q+\epsilon F)z) dyads, written in the two different blocks. They can be reserved **simultaneously**: choose two free C factors in the proposed decomposition whose quotient coordinates form an invertible 2×2 matrix; take h_0,h_1 in their span projecting to the two standard basis vectors. Rewrite the tensor as (D_0h_0+D_1h_1) plus the other ≤11 products, subtracting from each remaining free C factor its outside coefficients times h_0,h_1. It is an exact paired rebasing and uses no assumption on which terms are present. The residual is supported on common C. In each block its sum is
```
H(w)=E + a b u + F G(l+d) + (p−q+εF) z w
```
with completely arbitrary w in the common C space (the sign of the free difference is immaterial).

## The projection that eliminates both free corrections

In each A block replace q by p+εF, keeping x,p,a,F independent. This simultaneous projection kills every correction, whatever w. Equivalently, on the four kept coordinates the result is that of setting w=d and dropping the old q-coordinate. Thus a rank≤13 subtotal would give rank≤11 for the 8×8×4 tensor with two blocks
```
(x+p) y(c+l) + [p+εF, a] K [z+y, b]^T
   + F (z ε+G−ε b)(l+d) + ε F y l,
K=[[-l, l+d],[-c,c+u]].
```
These are fixed rational invertible basis changes on the projected A and B spaces. In the primed block the middle 2×2 slice matrix is ( -\sigma P K Q), with (P=\left[\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right]), (Q=\left[\begin{smallmatrix}1&0\\1&-1\end{smallmatrix}\right]), by direct entry substitution. Thus the middle four-square slice space is precisely simultaneous multiplication of two 2-vectors by the same arbitrary 2×2 matrix. This is the ordinary 2×2 multiplication tensor (up to factor order/isotopies), and not a restriction to a subspace of its four held variables.

## Saturated rank-11 obstruction, with generic reference handled

Choose an invertible reference f generically, right-normalize the slice matrices Y, and in the projected order use (x-tip, two middle rows, F-tip) per block. Let K_0 be the span of the two F-tip lines and let L_0 be the kernel of the two x-tip coordinate covectors. The commutators kill K_0 and have image in L_0. There are choices with commutator rank 6: the two middle commutators have rank two generically, and each far entry is nonzero generically as its alternating expression involves three independent held linear forms χ=c+l, ψ=l+d, l (primed analogues in the other block). Each exact block therefore contributes three. A1728 independently constructs a rank-six witness with reference (1,1,1,2), sees the support, the two full middles, all four distinct boundary character lines, and the two far-span rank-three witnesses. Each needed condition is a rational nonvanishing on a nonempty Zariski open. We can choose all such parameters jointly while avoiding finitely many zero normalizing factors in a hypothetical rank decomposition. This is an ordinary-rank argument, not a degeneration.

For rank≤11, the rank-six commutator forces exactly 11 products by Strassen's bound. The standard diagonal dilation of Y for a rank-11 tensor (A1363/A1543) has 8+3 blocks, with top-right U_x and bottom-left V_x, satisfying ([Y_x,Y_y]=U_yV_x-U_xV_y). Saturation of rank six gives im U_x+im U_y=L_0 and ker V_x∩ker V_y=K_0. Fix a suitable generic y; the same saturation holds on a nonempty open in x. By linearity, im U_x⊆L_0 and (V_xK_0=0) for **all** slices. This lifts the two right F lines and the two left x characters to four distinct simultaneous eigencharacters of the diagonal operators. Within each equal-character eigenspace one may choose a new basis and dual basis (the diagonal operator is scalar there), arranging for the two right eigenlines and the two left eigenlines to be actual terms. All remaining seven A factors then lie in L_0 and all remaining B covectors annihilate K_0; the four reserved terms vanish on the middle quotient. The seven middle terms form a minimal formula for 2×2 multiplication.

Use the ordinary characteristic-zero classification of minimal 2×2 multiplication formulas by de Groote (the same result as in A1363). It implies the following invariant property of the seven middle paired dyads in each orientation: they are independent, and their span contains no other rank-one rays. A1728 independently checks this on literal Strassen: the 21 off-diagonal monomials in the two-by-two minors of the paired dyad combination have coefficient matrix of full rank 21 in every orientation. Thus a rank-one linear combination has at most one nonzero coefficient. No generic choice of a particular Strassen formula is needed.

Now the block from middle input to F_t output is zero. Its comparison with the right reserved F_t term implies that each middle term whose A factor has a nonzero F_t component must have the held ray of ψ_t: otherwise independence and the rank-one ray classification would fail. Likewise the zero block from x_s input to middle output implies that a middle term whose B covector has a nonzero x_s component must have held ray χ_s. The four character rays are all distinct, so no middle term contributes to the far F_t←x_s block. The two boundary terms that could contribute there have held coefficients in (langle\psi_t,\chi_s\rangle). But the actual same-block far coefficient, after right normalization, is a nonzero multiple of l plus a multiple of ψ, hence outside this span. Contradiction. The residual projected tensor needs at least 12 terms. Restoring the two real outside reservations gives rank≥14 for the physical subtotal.

## What this closes and what remains

The 14→13 numerical pilot A1727 found no witness; it plays no role. The exact conclusion closes the three rank-14 targets from the reciprocal seed's A1726 one-plus catalogue. It neither excludes multilayer transfers or two-plus transitions nor claims that every rational parameter choice has the same one-plus catalogue. The remaining small cores, peels and catalogue coverage are separate exact artifacts, and the physical six-parameter one-contact construction is unchanged. Next seek nontrivial two-plus merges across different reciprocal pairs or transfer families with genuinely different neighboring cores, rather than retrying this exact rank-14 packet.

Independent A1728 exact replay output SHA-256 `92619fb21f63243371a20020620ce8447e228709d98f9280bbec5660faf0ea33`.
