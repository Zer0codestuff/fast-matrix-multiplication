# A1599 | At zero connecting δ, the entire exceptional projective line is excluded

Scope: A1463's hypothetical rank-14 completion U of the active 21-product core of the 6³ rank-153 algorithm. If a_A=τL_A≠0 and δ_B=0, **every** direction of a_B on the exceptional projective line through L_B from A1588 is excluded, including infinity, with arbitrary a_C and δ_A,δ_C. This now covers the whole line in every rotation; other components, δ_B≠0, and rank-152 overall remain open.

## A different held axis at infinity

A1588's finite-line witnesses lose degree at b=d_B. Hold B itself, the moving mode of the pole, rather than either fixed side. Write a_B=κ d_B with κ≠0, and for s=λ the A1534 rank≤13 pencil is
```
D(s)= C + t(s) L_A d_B L_C + ρ L_A L_B L_C + s L_A L_B c,
t(s)= −κ(τ/s+δ_A),  ρ=−τδ_C,  c=a_C−δ_Aδ_C L_C.
```
Choose the explicitly recorded f,u,v,w with f(d_B)=u(d_B)=v(d_B)=0, w(d_B)=1, and f(L_B)=0. The order-9 reference therefore stays exactly C_f, independently of t,ρ,ε for this pencil with s temporarily replaced by ε in the last term. The ordinary normalized commutator 8-minor is an octic F(t,ρ,ε) in the three pencil labels.

For fixed ρ,ε only w sees the t edit. Its rank-one direction means the commutator update has rank≤2, hence F is quadratic in t. Denote the two upper coefficients by F1,F2. In each rotation the exact certificate proves, identically in ρ and every transverse c,
```
F2(ρ,0)=0,   ∂ε F2(ρ,0)=0,   F1(ρ,0)=F1(0,0)≠0.
```
The finite exact interpolation proof is as follows. The reference is fixed by all edits. The matrix pencil of commutators is K0+ρB+tJ+εC+tεQ: the regular (ρ,ε) slice changes are scalar multiples of their same common matrix at each contraction, so their mutual commutator vanishes; the pole commutes with the ρ update as both use the same dyad. The t² coefficient and its ε derivative each have degree ≤6 in ρ by choosing two t columns in the determinant. Seven distinct rational ρ values suffice. At ε=0, joint (ρ,t) corrections have rank≤2 over the function field: a ternary combination is the commutator of two linear combinations (every bivector in dimension three is decomposable), and the underlying edits use a fixed rank-one dyad. Thus F(t,ρ,0) has total edit degree ≤2, making F1(ρ,0) affine in ρ. Its equality at the same seven nodes suffices. At each node use the exact 45-point degree-eight triangle to certify octic equality, and test the nine basis coordinates of c for the linear ε derivative; all vanish as above.

It follows that `s F(t(s),ρ,s)` tends to −κτ F1(0,0). By closure of the balanced quartic-product cone, this nonzero limit would still have to split 4+4. The exact F1 is a linear form times a homogeneous septic; a balanced split would force the septic to factor 3+4 over the algebraic closure, by assigning the linear factor to one of the quartics. For a 3+4 split, the degree-12 part of the septic's derivative ideal fits in degree-12 (G3,H4) of dimension at most C(11,2)+C(10,2)−C(7,2)=79. The observed rank is **81** in all three rotations independently modulo 101 and 1009, certifying the necessary condition fails in characteristic zero (not using rational factorization as absolute factorization).

Artifacts: `fmm_a1598_infinite_pole_fixed_reference_rho.py` and companion result find the nonzero octics; `fmm_a1599_infinite_pole_all_rho_certificate.py` and `FMM-A1599-infinite-pole-all-rho-certificate-result.json` independently reconstruct them by exact evaluations and verify both uniform nuisance identities and the septic ranks. For comparison, bounded F2 flip/plus walk A1592 found no width13 in roughly 150k visited schemes per rotation, but neither this negative walk nor the unsuccessful plain Koszul pilot is used in the proof.
