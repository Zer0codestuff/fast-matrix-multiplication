# A1640 — The five-slot pattern with two common slots is impossible

Scope: rank-14 completion U of A1463's six-square core, in characteristic zero. All three exterior circuits have size three. This removes one of the two remaining five-slot profiles of A1637, the one with two common slots and three private slots. It does not exclude other sizes or certify rank 152.

Let the common slots have exterior products τ,σ, τσ≠0 and τ+σ=1. Normalize their lifted factors by their individual exterior coefficients, putting the scalar weights τ,σ outside. In each physical mode let d be the difference of the two normalized *inner* factors, and let their weighted mean be p_i L_i. The mixed exterior coefficients yield (p_A,p_B,p_C)=(δ_B,δ_C,δ_A). The pair L_i,d_i is independent: otherwise the two common inner factors would both lie on L_i (or vanish, forbidden by minimality), contradicting exact rank(C/L_i)=13.

Write t=τσ and k=t(σ−τ). The common slots' inner partial tensor, on levels L,d, is
`p_A p_B p_C L_A L_B L_C + t(p_A L_A d_B d_C+p_B d_A L_B d_C+p_C d_A d_B L_C)+k d_A d_B d_C.`
There is one private slot from each circuit with no other exterior coordinate. In the A-exterior slice (other two directions kept inner), the common sum is p_B p_C L_B L_C+t d_B d_C. Subtract it from L_B a_C. Because L_B,d_B are independent, this residual dyad has rank one only if
`a_C−p_B p_C L_C=a d_C`
for some a, and its paired factors can be taken as (a L_B−t d_B)⊗d_C. Thus the original *inner* private A term is U_A⊗(a L_B−t d_B)⊗d_C for some U_A (its inner factor divided by its nonzero A exterior coefficient). Rotate, with free parameters b,c for private B,C, respectively. In particular a=0 iff a_C is aligned to L_C; b=0 iff a_A is aligned and c=0 iff a_B is aligned. By A1579 at most one of a,b,c is zero. When a=0, a_C≠0 forces p_B p_C≠0, and likewise in the rotations.

It suffices to study a formal 3×3×3 tensor with independent levels (L_i,d_i,U_i) in each mode: projecting back cannot increase rank even if an actual private U_i lies in a smaller span. In the A mode the three slices are (write p,q,r for p_A,p_B,p_C):
```
F = [ pqr  0  0;    0 tp  c; 0  0 0 ],
G = [   0 tq  0;   tr  k -t; b -t 0 ],
H = [   0  a  0;    0 -t  0; 0  0 0 ].
```
The U_A slice H has rank one. Reserve it, with arbitrary L_A,d_A coefficients; the remaining pencil can be F+yG+(λ+μy)H. Its determinant is exactly
`y (c−ty) (pqr t + b t q y + a b (λ+μ y))`
as an affine cubic, with the appropriate homogenization. Choose it to have three simple projective roots, except for one case explicitly semisimple below:

1. If all a,b,c are nonzero, choose λ,μ so the third factor is any linear polynomial; choose its projective root distinct from 0 and c/t.
2. If exactly one is zero and pqr≠0, rotate it to b=0. The polynomial has distinct projective roots 0,c/t,∞ because pqr t≠0 and c≠0.
3. If exactly one is zero and pqr=0, rotate it to a=0. The alignment a_C≠0 forces qr≠0, hence p=0. The pencil determinant reduces to b t q y²(c−ty), with a double root 0. The scalar c≠0 and F+λH is rank one (both contributions only in its second row), so its kernel has dimension 2. G+μH is invertible. Therefore the double eigenvalue is semisimple and the third eigenvalue is distinct, giving a diagonalizable matrix pencil.

In all cases an invertible reference in the pencil and three simultaneous eigenvectors after normalization give ordinary rank≤3 over the algebraic closure. Adding back H gives rank≤4 for the original five-product packet, contradicting C's exact rank14. A1640 independently expands all 27 coordinates and the symbolic determinant in the Python artifact; A1639's explicit exact commuting-extension pilot preceded this closed all-parameter proof and is not needed.

Only one profile remains if every circuit has size three: one common slot, two pair-only slots of different pairs, and one private slot in each leaf circuit, with union size five. Source tensor unknown's more general large circuit branches remain open.
