# Commuting skew-25 chart forces a genuine extra right saturation dimension

6×2×8 exact, char0; l=6, ρ=6, H-rank25 with the commuting quotient of F438. Assume dim P_N=9 and J⊂P_N, its necessary outcome. This gives another precise structural reduction; not a global new lower bound.

## Saturate without using only the output kernel

In the normalized first-column diagonal chart, write P_N=J+k z with z∈P. For u∈N and physical diagonal ratio d∈D, d u=w(d,u)+δ_d(u)z with w(d,u)∈J. The family of functionals δ_d on N spans dimension≥2; otherwise its common kernel inside the three-dimensional N would have dimension≥2 and consist of u whose all diagonal translates lie in J, forbidden by F339. Diagonal commutation for d,e, then quotienting by P, gives

  δ_d(u)[e z] = δ_e(u)[d z]  in k^R/P,

because d and e multiply J into P. Two independent δ imply [d z]=0 for every d, by separation of the two scalar functionals. Therefore **D·P_N=P**, not merely D·P_N⊂ker W. In physical unnormalized notation, write L for the fixed six-dimensional actual first-column diagonal family, B₀ for the eight bottom right coefficient evaluations, and P=L·B₀. Then

  B̂={v∈k^R:L·v⊂P}

has dimension at least9, independently of the choice of generic reference diagonal D₀, since it contains D₀⁻¹ P_N. It contains B₀; the additional dimension is genuine.

## Yang comparison with any chosen extended bottom subspace

Let B₊⊂B̂ contain B₀ and have dimension h, and J₊=D₀ B₊= a subspace of P. Define the usual Yang map Φ with u_i still living in the eight physical right coordinates, but *allow skew-array inputs in B₊*. Divide out by J₊ and use the projected F_i with outputs in P/J₊. Denote the projected skew operator by H₊. The usual cancellation of skew terms still holds for the extended skew inputs, purely by diagonal commutation. If Φ₊=0, divide by the invertible D₀ as in Yang and apply W. The physical vector Σ_{i≥1} e_i⊗u_i lies in W D_{0,1} B₊: all terms involving W L·B₊ vanish. This image contains the eight-dimensional physical reference-row copy e₀⊗U, so its possible intersection with the other five rows has dimension ≤h−8. Thus the image of ker Φ₊ under projection to u tuples has dimension ≤h−8; its skew-only kernel is exactly ker H₊. It follows

  rank Φ₊ ≥ 40 + rank H₊ − (h−8).

Its target dimension is (14−h)+5(20−h), so **rank H₊≤66−5h**. In particular for h=9 it is at most21 (already ≥20 on the original U by F438's commuting quotient); for h=10 it is at most16. In the h=9 case, choose the commuting quotient A_i on W′=P/J₊ where J₊=P_N. The commutator compatibility tests on the one extra input vector can increase the skew rank by at most one. Explicitly the vectors A_i F′_j(z)−A_j F′_i(z) span at most a line because the original skew-annihilator first-coordinate projection comprises all W′*; restrict it to annihilate these new vectors.

## If the h=9 pointwise product were nonsingular

At h=9, dim P=14 is minimal for D×B₊. If that product has no zero divisors for generic t (and we choose such B₊), joint projective coordinate groups on the two sides are bijective, as in F421. For ≥16 groups Vallès on P⁸ (s=6) gives full binary-form convolution; the physical B₀ is a hyperplane in the degree≤8 normalized B₊. All slots are covered, since generic original bottom evaluations were already nonzero. The space of physical right inputs paired with their T-shifts has dimension at least 2·8−10=6, so the five left shifts yield 30 independent discrepancies as in F438. But dim WT kerW≤20−14+1=7. For 14/15 groups, the left coordinate groups of the extended and physical cross maps are the same, and the physical cross map still has span dimension14. At most one pure-direction relation remains; generic physical residues therefore lie in a fixed output support dimension≤3, as in F421, contradicting R≤68. Thus a surviving such branch would require zero divisors on the extended product (or a conceptual distinction when only special t even admits a nonsingular B₊, for the low-g argument).

There is no claim that strong normalization automatically extends past the actual eight physical bottom dimensions, so an arbitrary B₊ is not assumed to be a nonsingular multiplication pencil. Eliminating possible extended zero divisors is a separate remaining issue.

### Upper bound for the full crossed kernel (separate consequence)

Write Z={v:W L·v=0}, so B̂⊂Z and Z contains the physical B₀. Without assuming J_Z=D₀Z⊂P, the same enlarged-skew argument works: take l_Z=dim((L·Z)/J_Z), h=dim Z, with quotient by J_Z and skew arrays in Z. It bounds rank H_Z≤l_Z+52−4h at R=68. Yang's abstract skew inequality gives rank H_Z≥(5/2)ρ_Z+(3/2)l_Z, hence 5ρ_Z+l_Z≤104−8h. In the ρ=6 branch a generic original F₁ already surjects onto P/J (dim6), so its image after further quotient by J_Z has rank at least 14−h, and the same lower applies to ρ_Z and l_Z. Thus 6(14−h)≤104−8h, i.e. **dim Z≤10**. If h=10 equality forces l_Z=ρ_Z=4 and J_Z⊂P. At h=9 one has ρ_Z=5 and 5≤l_Z≤7 when J_Z contains the nine-dimensional saturation subspace (hence itself is in P); here ρ_Z could be 6 only if 5ρ_Z+l_Z≤32 were possible with l_Z≥ρ_Z, which it is not. Therefore the commuting branch ρ=6 has crossed-pencil generic nullity 9 or 10; eight right minimal-index-one directions are furnished by the actual two physical right columns. No conclusion that the remaining one/two directions also have degree one.
