# A1653 — Exact rank-four compression except a genuine rank-five scalar stratum

Scope: the remaining five-slot containment pattern of sizes (3,3,4) in A1652. Here I_A={j,k,a}, I_B={j,k,b}, I_C={j,k,b,p}; j,k are common, a is A-private, b is BC-only, and p is C-private. This excludes every instance of this local profile except the stated explicit parameter stratum. A rational rank-five *local packet* on that stratum shows that rank-four recompression alone cannot close it. It is not a completion of the full C14, nor a rank-152 algorithm.

## Normalize the actual five terms

Normalize the j,k exterior coefficients inside each factor and keep their original outer weights τ,σ (τ+σ=1, τσ≠0). Let (ar X,ar Y,ar Z) and (X',Y',Z') be their weighted means and differences. Set (t=τσ,k=t(σ−τ)). Normalize b as (X_b(Y_b+s_B)(Z_b+s_C)). Mixed exteriors give
```
bar Y = δ_C L_B,   bar Z = δ_A L_C,   bar X + X_b = δ_B L_A.
```
The trailing lifted A-space of I_B has rank two and contains (ar X+s_A,X'). Since (X_b) has no exterior A component and is nonzero, (X_b=mu X') for some μ≠0. Thus (L_A,X') are independent by A1642. Likewise (L_B,Y') and (L_C,Z') are independent: otherwise both common inner factors of that mode would be on L (or zero), contradicting A1642/minimality.

In the B exterior contraction with the other legs inner, the coefficient along (X') gives (Z_b=(e L_C-t Z')/mu) and (a_A=δ_Aar X+e X'). Put (p=δ_B,q=δ_C,r=δ_A,g=e-mu r). Then (g≠0) since (a_A=pr L_A+gX'), and (g=0) would make the B slice rank one, excluded by A1643. In the A exterior slice, the private A dyad is ( (lambda L_B-tY')Z'), with (a_C=qr L_C+lambda Z'), so λ≠0 (else A slice rank one).

For C exterior, put (W=tY'+mu(Y_b-q L_B)). Then the private C dyad is (L_A(a_B-pq L_B)-X'W). W cannot be zero: otherwise this dyad would vanish or force the private C term's A factor onto L_A, forbidden. A rank-one residual with independent L_A,X' therefore gives (a_B-pq L_B=
u W), and the private C pair is ((
u L_A-X')W), with ν≠0 (else C slice rank one).

Use formal bases (L_A,X',X_a), (L_B,Y',W), (L_C,Z',Z_p); any linear dependencies in the actual basis only help by projection. Write (kappa=k-mu t+t²/mu). The three A slices of the five-term inner packet are
```
F = diag(pqr,pt,ν),
G = [ qg       0       0;
      -tg/μ    κ       0;
       e/μ    -t/μ    -1 ],
H = [0 λ 0; 0 -t 0; 0 0 0].
```
They are obtained from the two common terms' exact mean/difference expansion plus the three indicated private/pair terms.

## Pencil classification

H is rank one. Reserve it and adjust the other pencil by arbitrary multiples (z=alpha+eta y). Its determinant is
```
det(F+yG+zH)
= (ν−y){ q(pr+gy)(tp+κ y) + t z [−qpr+gy(λ/μ−q)] }.
```
This is a homogeneous cubic after putting back the affine reference coordinate. Let (Q_0(y),Q_1(y)) denote the quadratic and linear expressions in braces (with the factor t included in the latter). If (Q_1) is nonzero, the pencil quadratics (Q_0+Q_1(alpha+eta y)) have simple projective roots generically: each common root of (Q_0,Q_1) is simple in a generic member because a nonzero homogeneous linear form has a simple zero, and away from the single root of (Q_1) the moving linear factor can arrange a simple other root. This can also be seen by the two-dimensional system of quadratics (Q_1 cdot S_1), which already contains squarefree forms. The only possible forced common root with (ν-y) is y=ν. It occurs precisely when (q≠0) and
```
tp+κν=0,        λ = μ q (pr+gν)/(gν).
```
Indeed pr+gν=0 cannot also make (Q_1(ν)=0), since λ,g,ν are nonzero. If q=0 the coefficient of z is λtgy/μ and its only fixed root is 0, not ν. If Q_1 ≡ 0, then q≠0, pr=0, λ=μq. For p≠0 the static quadratic has two distinct projective roots (with the infinite root admitted), except that the second can coincide with ν exactly in the forced case above. For p=0 and κ≠0, the static quadratic has a double 0 but F is rank one, so this double eigenvalue is semisimple. For p=κ=0 we are already in the forced case. Thus except that forced case there is a diagonalizable order-three pencil with rank≤3, and the complete 5-term packet compresses to four.

In the forced case, change to B slices and reserve the combination (L_B^*+(lambda/t)Y'^*) (the superscripts denote the formal coordinate functionals). Under the two forced equations that slice has row 2 equal to −1/ν times row 1 and zero row 3. If p=0 it vanishes, and the whole tensor is at most 2×3×3 (rank≤4). If p≠0 it has rank one. The determinant of the remaining B-pencil (Y'^*+y W^*+z(L_B^*+lambda Y'^*/t)) is
`−tν y(−gt+e y)/μ`.
If e≠0 its projective roots are 0, gt/e and infinity, distinct, again giving a rank-four packet. Therefore only the **forced case with p≠0, e=0** remains.

## The exceptional local tensor really has ordinary rank 5

In that stratum (g=-mu r≠0) so r≠0; q≠0, and λ≠0 implies (p≠muν). For any linear adjustment of the original A-pencil, y=ν is a double root with the matrix at y=ν of rank exactly 2: in the first two columns the upper block has rank one with nonzero first entry (q r(p-muν)), while the last row is ((0,-tν/μ)), independent of the first row. Thus a regular adjusted pencil never has rank ≤3 (the double root is defective). If the determinant is identically zero, the only linear adjustment is (z=p-mu y). This singular pencil has no common right or left kernel: (F+pH) has right-null line satisfying (q r x+lambda y=0,z=0) (here x,y,z are vector coordinates), and the last row of (G-mu H) does not kill it; the left-null line of (F+pH) is its second row coordinate, likewise not annihilating the other matrix since tr≠0. A concise singular 3×3 pencil cannot have tensor rank 3, since a 3-dyad formula with full paired dimensions would simultaneously diagonalize it, making its determinant a nonzero product of three linear forms. Consequently no adjustment yields rank≤3.

If the full tensor had width≤4, the fixed nonzero rank-one slice H could always be reserved by the same rank-one replacement identity used in A1643. Removing its single atom would leave precisely such an adjusted pencil of width≤3, a contradiction. So the exceptional *formal* tensor has rank 5. For example take (	au=sigma=1/2,mu=
u=q=r=1,p=3/4,e=0,lambda=1/4). These satisfy the forced equations and t,k as required. The exact symbolic/replay companion verifies both determinants and this instance. This packet leaves open the compatibility with the actual inner C14 and any degeneracies of its formal bases; importantly, scalar/exterior-slice constraints alone do not guarantee a saving in this remaining pattern.
