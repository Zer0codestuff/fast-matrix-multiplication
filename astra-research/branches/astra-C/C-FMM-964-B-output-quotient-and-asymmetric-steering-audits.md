# C964 — Independent B audits: output quotient and asymmetric steering

Internal only, no publication. Both scoped source audits passed.

## A. Regular Schur after arbitrary linear output loss

Source RR-REGULAR-SCHUR-LOWER-ROBUST-OUTPUT.md, SHA 07016aca671ae1f322b9f7ae6ba49780e8743e8647607433d2d25bee11eaf340. For h lost output dimensions on a balanced D-regular graph, the proved result is
\[
 R(T_{G,w}\bmod H)\ge E-h+(w+1)N-(w+2)h/D-O(N/\sqrt D),
\]
uniformly w≥2. It concerns ordinary exact rank, not the formal quadratic extension in C960, and allows arbitrary linear output loss.

- Width-two wrong-lane encoding kernel physical dimension is ≤h/D by right pivot coordinates; $J=D_0 Z(U)$ can lose that dimension. The alternating-array kernel calculation bounds additional x-projection by h, not dh, via the injective neighborhood map modulo all columnwise multiples of u₀. Thus Q1 charges h/D and h/(D−1) in the two different terms. Degree D−1 prefix still works on the original physical graph even if the remaining requested coordinate degrees are irregular.
- The second pivot quotient is injective on the actual restricted image of the intermediate quotient tensor. Then projecting each block's output factors to its own actual image doesn't alter any block tensor. Total lost dimension on the corresponding original physical restricted image is at most h+k with k the extra small-block loss. Both physical pivot tests can be done prior to either loss. The box estimates remain valid even if the visible dimension bound is negative (the desired rank-prefix lower is then already vacuous).
- After width restriction on A, the quotient tensor uses only the corresponding B factor space. The deleted-lane joint B encoding need not be concise. Its kernel's projection on each physical discarded lane has dimension at most h/D because test A in that lane alone; its full kernel dimension is at most the sum. This justifies selecting the indicated distinct B pivot terms modulo the retained lanes.

**Further expander refinement (analytic, optional).** In the large-slot test, let X denote the A kernel physical subspace (dimension x) and Y the wrong-B kernel inside physical $V_*$ (dimension y), with $s=N-\dim V_*$. Choose physical row pivots I for X, column pivots J for Y, and extend J to a pivot set K of $V_*$. Such extension exists because projection of $V_*$ to J is onto (it already surjects on Y). Let $V_0$ be the subspace of $V_*$ that vanishes on J. It has pivot coordinates $K\setminus J$. Then the image of $T(X,V_0)$ is zero on physical columns J and has dimension at least $Dx-Ds-|G[I,J]|$ by the independent edge coordinates $I\times(K\setminus J)$. The image of $T(\mathbb F^N,Y)$ projects onto all Dy edge coordinates at J. Both images lie in the same total lost-output subspace of dimension at most h+k, and the former has zero projection onto J, so
\[
 D(x+y)\le h+k+Ds+|G[I,J]|.
\]
For centered adjacency norm λ and θ=λ/D, mixing bounds the last term divided by D by $xy/N+\theta\sqrt{xy}$. Use individual $x,y\le h/D+O(N/\sqrt D)$, hence the combined loss is $h/D+O(N/\sqrt D+\theta h/D+h^2/(D^2N))$. In width two this improves Q1+Kneser to leading loss coefficient 3 instead of 4 for expanders with small h/E; after the audited width lift it is
\[
 R(T_{G,w}\bmod H)\ge E-h+(w+1)N-(w+1)h/D
       -O\!\left(N/\sqrt D+\theta h/D+h^2/(D^2N)\right).
\]
Constants absolute since width lift adds its exact proportional loss. This does not claim smaller total loss for very irregular high-h graphs; the audited original bound continues to apply independently.

## B. All-degree asymmetric-steering compiler, §§1/4

Source RR-ASYMMETRIC-STEERING-ALL-DEGREE-COMPILER.md, SHA 469ae34d653eeb526a573dbe796b191c7fa1febda6db5b406098efc68a0fdb15. Audited here only the asymmetric palette/RR dimension and quantitative compiler claims in §§1 and 4 (coordinate and pregate identities handled separately).

- Since $\deg A_s=m-G-h$, role interpolation subtracts G independent scalar constraints from $\ell(A_s)=m-G-h+1-g$, yielding affine codimension $c_s=2G+g+h-1$. With $d_R=2c_s+\lceil m/F\rceil$, the proposed smaller divisor is nested in $A_s$ (its degree bound has huge slack). Subtracting roles still gives degree $d_R+g-1>2g-2$, so the smaller fibre dimension is exactly $d_R$. The product space $L(A_r+B)$ is in the injective evaluation space $L(C)$; its degree gives $\dim X=d_R+2G+g-1$, not a guessed bound on field product sets.
- The large steering fibre nontrivial multiplicative coefficients have bound √Q by the affine-character argument already audited. Fourier Parseval on the *small* fibre gives variance at most $QN_R/(Q-1)$, yielding failure probability $O(p^{2c_s-d_R})=O(p^{-\lceil m/F\rceil})$; removing zero affects only fixed factors. With at most Q types, constant 3F trials suffice. The same role values on both sides justify the fixed matching shifts, even though no right/left size symmetry is present.
- Recomputed binary cutoff loss .00004819735895…, bank η .00005273629246… (strict gap .00000453893…), and ternary loss .00004036825674…, bank η .00004721691886… (gap .00000684866…). Minimum other inner gaps from θ and 6θ are positive by > .000677 and > .000809 respectively; shared-asymmetric gap is > .0000261346 / .0000233951. These margins are constant despite finite degree, role rounding, and the small o(1) terms. The target common surplus $Q^{-1/50000}$ remains strictly below both shared savings and both bank savings.
- C948 supplies integer-linear elementary-p-group convolution with no data division; the bank and both pregate maps have fixed central first-side coefficients and inner dimension smaller than both outer dimensions, as required. All group-direction labels are predetermined. Output count per Fourier/base dimension bounded by $(|M||X|)(Q/|X|)(Q^2/|M|)=Q^3$, with transform overhead polylogarithmic. Asymmetric thin gap and normalized aspect interval stay fixed. No variable scalar pair is hidden in this linear part; actual matched tape products remain separate and ordered. This audit supports near-linear all degrees, not exact O(E) work there.
