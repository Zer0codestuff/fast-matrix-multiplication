# Uniform E37 A-row completion, including the formerly dense direction

For every integer d≥5 let L=d−1, D=d, t=d−2. Source odd size is N=2d+1. Apply the E35 two-cut explicit column fills (fresh gamma on vertices 2,3) and E37 shear on axis 0 that copies adapted row d to row y=d+3 and sets the complementary C column y to zero. Now allow an arbitrary increment u on that unobservable A row, without changing C or the final multiplication identity.

## Uniform protected subspace

Use u_{d+j}=0 for j=0,…,d−1 and u_0=u_2. This gives d−1 independent real directions. Neither the old E35 X column completion nor the missing raw lower row changes: the formulas in `E35-ODD-ARITHMETIC.md` can see row d+3 only through the lower diagonal coordinate u_{d+3}, which is zero. Write p_j=u_j+u_L for 0≤j<L, p_L=u_L, p_D=0, g=(p_3−p_2)/3. The normalized dual basis P′=P/t,Q transforms this row increment into (+ on upper logical row 3, − on lower row 3) times the raw row whose signed colour-0 and colour-1 columns are p_j. For the upper/ordinary and lower/ordinary raw blocks, multiplication by the displayed row of Q gives p_j because the lower half of u vanishes. The extra raw upper column has zero direct coefficient, and the added raw lower column is zero because the signed row sum is zero. The gamma increment is g: its only participating X entries that change are X₂(3,2) by −p₂ and X₃(3,3) by p₃. Ordinary a_j,b_j change by opposite quantities g−δ_{j3}p₃; their weighted sums cancel, and the synthetic changes are g and −g because the raw D,D and its q are unaffected. Therefore in A

```
δY_k(i,j) = s_k · (g + [i=3] p_j − [j=3] p_3),   s=(1,−1,−1,1).
```

This exact identity protects every A zero in the E37 symbolic certificate. Outgoing edge (3,j) slots 0 and 3 use −(Y₂+Y₃) or Y₂+Y₃+ell₃, and ell₃=Y₂(3,3)+gamma has zero increment. `vert(3),3` is −2ell₃. `column(3,j),4` uses Y₂+Y₃. `boundary(3),15` uses −(Y₂+Y₃) on arc (3,D). The additional shared-zero vertex slot `vert(3),1` uses ell₃. The remaining triangle `tri(0,2,3),barred1` has increment p₂−p₀=0. All the C-zero families are protected automatically as C is unchanged. For completeness, on the full 2d-dimensional increment u the protected directed edge (3,j),slot0 rows force all lower coordinates except u_y and u_{2d−1} to zero and force u_{2d−1}=u_y (use the signed last-row basis at j=L). Slot3 further forces u_y=0 since its remaining ell₃ increment equals −u_y. Then the triangle forces u₂=u₀. Thus the protected rank is exactly d+1, in accordance with the independently enumerated d16 and d23 Jacobians. This maximality is for the protected-row topology only.

## Kill another d−1 products, uniformly and without solving

Use unweighted A trace forms, leaving the synthetic factor −t on C. At the unmodified shear let

- q₀ be the colour-0 cube at (0,1,2), with increment p₃−p₂;
- q₁ be the unbarred triangle at (0,3,1), with increment p₂−p₁;
- q_j be the colour-0 cube at (0,3,j), j=4,…,D, with increment p_j−p₂ (including j=D with p_D=0).

These follow by adding the three corresponding signed entries in the δY formula. None of the tags is in an E35 deletion or E37 A/C-zero family. Set

```
u_0 = u_2 = q_L
u_1 = q_L + q_1
u_3 = q_L − q_0
u_j = q_L − q_j             (4 ≤ j < L)
u_L = q_D − q_L
u_d = ... = u_{2d−1} = 0.
```

Indeed p_0=p_2=q_D, p₁=p₂+q₁, p₃=p₂−q₀, p_j=p₂−q_j for 4≤j≤L, so every chosen A form becomes zero. This explicit fill takes d−2 additions after computing the already-present pivot signals and d further additions to join with the copied physical row. The rank count follows from the independently proved E35 and E37 bases:

```
shape (2d−1,2d,2d+1)
rank ≤ R_odd(2d+1) − [4d(d+1)+6d+2] − (5d+4) − (d−1)
     = R_odd(2d+1) − 4d² − 16d − 5.
```

The term indexed by the synthetic D gives the additional independent direction beyond the earlier `d−2` sparse update family. The construction is a rank upper bound, not an optimality claim. Uses unchanged E-branch `E37-odd-shear-uniform-zero-certificate.json` (6,859 exact coefficient checks) for baseline row/column vanishing. `E37-ODD-ROW-COMPLETION-n{33,47}.json` contains independent finite solving, exact dense rational checks and arithmetic budgets; these choose a computed fill in the same topology, while the formula above defines the direct uniform route.
