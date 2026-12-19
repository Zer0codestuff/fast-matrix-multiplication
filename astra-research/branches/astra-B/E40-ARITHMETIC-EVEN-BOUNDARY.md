# E40 arithmetic: explicit complete B fill on the odd side, and the even-side obstruction

The E40 construction with A and B complete fills is from branch E and branch B's E38 A route. This note gives a direct linear compiler for the B solution, its compatibility with B's clean gamma A variant, and the distinct triple-defect boundary. Our finite 31×31×32 results do not improve the pinned closure (which already has rank 13,958 at that shape).

## Explicit complete B fill when the last dimension remains odd

Let the cut B lower rows be h∈S₁, including h=3, and t=d−2, L=d−1, D=d. Use the same raw B gamma anchor (2,3) as E. For each cut row let P_hj,Q_hj denote its top/lower raw signed x-coordinates in real columns and x_h its adapted X coefficient; write Pbar_hj=P_hj−P_hh, Qbar_hj=Q_hj−Q_hh. Let the following names represent the **original sheared** B factors to be zeroed:

- q_Γ at the unbarred cube (1,2,L), whose derivative is G=3δΓ.
- q⁺_hj and q⁻_hj at the two real cubes on (1,h,j), with (2,h,j) for j=0,1. These give the Pbar/Qbar systems respectively.
- q_gap,h at the unbarred triangle (0,h,1), h≠3; q_col,h at column(h,0) slot1; q_synth,h at the unbarred cube (1,h,D).

Set G=−q_Γ. For j outside S₁ use Pbar_hj=−G−q⁺_hj, Qbar_hj=−G−q⁻_hj. For j∈S₁\{h} use Pbar_hj=q⁺_j1−q⁺_hj and Qbar_hj=q⁻_j1−q⁻_hj, and the diagonals Pbar_hh=Qbar_hh=0. Set D_h=P_hh−Q_hh:

```
D_3 = q⁺_32,
D_h = −q_gap,h − q⁻_h1       (h≠3),
P_hh = q_col,h − Pbar_h0,
Q_hh = P_hh − D_h,
x_h = P_hh − G − q_synth,h + (Σ_h D_h)/(2t).
```

Proof of the last four equations: G=Q_33−P_32; the gap triangle derivative is D_h−Qbar_h1−G; the column pivot derivative is −P_h0; and the synthetic cube derivative is G−P_hh+x_h−(Σ D_h)/(2t). This last term is from δa_D = δΓ−(Σ D_h)/(2t). To get the physical B increment row, reconstruct P,Q and use

```
u_j = P_hj − P_hL                 (j<L)
u_L = P_hL − x_h
u_(d+j) = P_hj − Q_hj             (j<L)
u_(2d−1)=P_hL−Q_hL+Σ_(j<L)u_(d+j)
u_X=x_h.
```

The formula uses O(ℓd) additions and one shared nonunit scale on the indicated sum, with no dense solve. `compile_E39_AB_double.py --fast` compares every entry of these formulas with independent exact linear elimination in the staged basis; it prices the best of shared pivot-form, dense-physical, and explicit formula DAGs.

The clean-Γ_A A fill of `E38-MULTIROW-UNIFORM.md` still works when these B rows are filled: the extra opposite-axis A zeros depend only on Y₀+Y₁, Y₂+Y₃ or its diagonal ell/u, unchanged across the upper-only A variation. Its cube pivots remain disjoint, including j=0 on the B side which takes the reverse orientation from A's cube with j=2. The E40 Q bound therefore improves by one with clean Γ_A, independently of the exact B-space nullspace calculation. E38 selected-only cubic identities remain disjoint and continue to hold under arbitrary B palette values. The same lead-term linear budget `r+90 C(d,3)−8 C(k,3)+O(d²)` applies: the full B formula is O(d²), and all of its pivot signals themselves have bounded-length indexed recipes.

## Triple-defect boundary: full B is not a rank improvement on these zeros

When the last dimension also drops X, E35 puts an oblique X fill on B rather than leaving its last physical column independent. Each newly copied lower row h forces the **remaining B factors** of edge(h,j), slots 2 and 5, to vanish for j≠h: these slots are −(Y₂+Y₃) and Y₂+Y₃+ell_h. Under the copy, the lower raw row at h equals the one at 0, on which the E35 X fill gives Y₂+Y₃=0. The fill cancels the real diagonal upper contribution B[h,h]+B[h,L]+f_h because the two copied-lower-row terms in f_h coincide. Hence ell_h=X₂(h,h)+X₀(h,h)=0.

For an unrestricted row increment let a_h be its lower diagonal coordinate and p̂_hj,q̂_hj the ordinary raw top/lower row actions. The prior X fill changes the extra synthetic entry of row h by −a_h and that of row L by −Σ a_h. Thus raw δX(h,j) on real columns is `(p̂−a_h, −q̂+a_h, −p̂, q̂)` and δ(a_j+b_j)=0 (on every selected j, q̂_jj=p̂_jj−a_j). Preserving the two edge slots requires p̂_hj=q̂_hj for real j≠h and δell_h=−a_h=0. This sets all lower coordinates to zero: at j<L, p̂−q̂=u_(d+j); at j=L one gets u_(2d−1)=Σ_(j<L)u_(d+j). Hence these prior zero forms alone impose d independent conditions per deleted B row; the already available upper-only ℓd independent directions are all that remain in this protected row topology. As before, releasing s independent protection equations costs at least s zero products, so it cannot produce a net gain by new independent pivot directions. This is not a global lower bound on rank of an oblique/coupled scheme or on dependent zero families.

Independent negative fixture: using all 32 directions for B at d16,k=ℓ=1, with exact pivot checks and 2,976 dense Q output checks, raises payload rank 14,045→14,060 after clean Γ_A: +16 fresh independent pivots, 31 formerly zero factors reactivated. This quantified failure is in `E40-SQUARE-COMPLETE-n33-clean.log`; the older compatible upper-only result is `E39-DOUBLE-AB-ARITHMETIC-n33-k1l1-triple-clean.json`.
