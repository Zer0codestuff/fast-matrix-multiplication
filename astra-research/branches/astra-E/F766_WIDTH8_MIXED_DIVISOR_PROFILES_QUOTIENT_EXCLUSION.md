# F766. Width-eight mixed divisor profiles excluded by lifting a negative quotient

Private candidate continuation of audited F756 and F759. This excludes every paired width-eight saturation whose normalized kernel on either side has the mixed divisor profile (4,3)+(0,1) or (3,4)+(1,0) with no punctual defect, including the poor-lane cases left by pair-span/formal-inclusion tests. It does NOT handle the distinct single (4,4) plus punctual discrepancy profile on both sides, so it is not an unconditional lower of 25.

## 1. Remove some actual source blocks before lifting the quotient

Take the width-torus-fixed degeneration from F756. Work on whichever side has a mixed profile (swap U,V and use the paired dual if needed, which is itself the term image of the dual wedge). On that side let D be the rank-one quadric, L=O_D(3,0), and put G_w=Q²,F_w=(Λ²Q)². Its kernel structure under the torus gives two full-width F_w blocks, four plain-width G_w blocks, and two modified widths P_major,P_minor. Write S_j=L(−Γ_j), with P_j fitting 0→G_w→P_j→i_*S_j→0 via the actual K_w.

Over the DVR, **quotient H by the images of the fixed domain blocks G_w belonging to the four plain widths and the one major width**. This map, denoted k_delete, specializes to the injection of those G_w sheaves into H₀ (on the major width it is K_w into P_major, still a sheaf injection). The entire map is a sheaf injection and its quotient Hbar is flat over the DVR: locally any relation reduces to zero mod ε and can be iteratively divided; flatness of the quotient follows directly because the reduction of k_delete is injective (Tor with the residue field vanishes). Equivalently chosen source kernel is zero since the full K under a rank-saturated approximation is generically invertible. No assumption that the special map is an injection on every pointwise fiber is needed.

Then
```
Hbar₀ = J₀ ⊕ N₀,      J₀=F_w²⊕P_minor,      N₀=i_*S_major.
```
There are liftable source maps from G_test=G_w³ to Hbar, given by the two remaining full widths and the minor width; they reduce to actual K_w maps landing in J₀. Also Hbar_η is a quotient of a sum of Q: the genuine generic H_η=⊕_{24}(Q/O·a_i) is already a quotient of Q^24. This uses no reflexivity of Hbar.

## 2. Injectivity for the quotient obstruction

We claim Ext¹(J₀,N₀)→Ext¹(G_test,N₀) is injective under precomposition by the three native K_w. For a full width the preceding short exact sequence has quotient i_*L; for the minor width it has quotient i_*S_minor. Thus it suffices to show
```
Ext¹_X(i_*L,i_*S_major)=Ext¹_X(i_*S_minor,i_*S_major)=0.
```
For any two lines S,T on the Cartier divisor D, the local Ext sequence (or adjunction with the two Tor terms of restriction) has
```
0 → H¹_D(T⊗S⁻¹) → Ext¹_X(i_*S,i_*T)
  → H⁰_D(T⊗S⁻¹⊗N_D)
```
exact at the first two positions, where N_D=O_D(2,2). The map to the last space need not be onto, which is immaterial.

For major (4,3), minor (0,1): S_major=O_D(−1,−3), S_minor=O_D(3,−1). The two differences are (−4,−3),(−4,−2), with h¹=0 by Künneth; their normal shifts are (−2,−1),(−2,0), with h⁰=0. For major (3,4), minor (1,0): S_major=O_D(0,−4), S_minor=O_D(2,0). The differences are (−3,−4),(−2,−4); their normal shifts are (−1,−2),(0,−2). The same vanishings hold. All are characteristic free. Moreover Hom(Q,N₀)=H⁰(Q_D*⊗S_major)=0 in both cases since Q_D* embeds in O_D^4 and S_major has one negative degree.

## 3. Lift the negative quotient, not a high inclusion into fixed ambient width bundles

For completeness the small-extension step is elementary. Suppose Hbar_n→N_n is a flat quotient, with flat kernel J_n, such that G_test→Hbar_n lands in J_n. Let K=ker(Hbar_(n+1)→N_n) by reduction. Under ε^n Hbar_(n+1)=Hbar₀, embed J₀ in K. Then
```
0 → N₀ → K/J₀ → J_n → 0
```
is killed by ε^n (ε^nK reduces into J₀); its class in Ext¹_{X_n}(J_n,N₀) is identified by derived restriction with Ext¹_{X₀}(J₀,N₀) because J_n is flat over the artinian base. Its pullback along G_test→J_n splits by the actual lift of the source map into K. The obstruction is therefore zero by §2. Choose a splitting and pull back the section image to get J_(n+1); the elementary flatness criterion for the small extension gives J_(n+1) and the quotient N_(n+1) flat (the ε^n submodule is respectively J₀ or N₀ and reduction gives the previous kernel or quotient). The tested maps reduce to zero in N_n, and their remaining image in ε^n N_(n+1) would be a map G_test→N₀. This vanishes because Hom(Q,N₀)=0. Hence no corrective maps or full span of residuals in *Hbar* are required. The construction is compatible and starts from the obvious quotient onto N₀.

By Grothendieck existence after completing the DVR, there is a nonzero flat quotient N of Hbar with special fiber N₀. Upper semicontinuity of Hom(Q,N) (section dimensions of Q*⊗N on projective X) gives Hom(Q,N_η)=0. But Hbar_η is a quotient of Q^24, so its nonzero quotient N_η is also a quotient of Q^24. This is simply impossible. This proof neither assumes any formal lift of the full F_w inclusions nor needs an ambient projection to F_w or a generic double-dual identification.

In particular the C991 (6,2)-poor/(5,3)-poor Ext profile and its module countermodel do not obstruct this modified *quotient* induction: they addressed preserving high inclusion into H, not eliminating the actual major source first and lifting its negative cokernel.
