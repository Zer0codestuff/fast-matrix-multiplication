# E42: use repeated π factors as physical B completion pivots

## Uniform rank bound over Q

Let d≥5, k=|S₀| and ℓ=|S₁|, where `3 ∈ S₁ ⊆ S₀ ⊆ {3,…,d−2}`. Start from the E35-strong odd construction, take the E38 clean-A physical upper fill, then the E40 full B physical fill on `(2d−k,2d−ℓ,2d+1)`. Let `Rodd=(8d³+54d²+76d+9)/3`. With the two selected-only cubic moves (E38 A and E41 B), an achievable product bound is

```
Rodd − [4d(d+1)+6d+2]
     − k(6d+4) − 4 C(k,2) − 2 C(k,3)
     − ℓ(6d+1−2k) − ℓ(ℓ−1) − 2 C(ℓ,3)
     − ℓ(d−k−1).
```

The last line is the new gain relative to exactly the same clean E40/E41 construction. This is an upper bound, not an optimal-rank claim. In the ground-field model only, the arithmetic completion remains `O(ℓd)` linear gates over Q.

## Proof of pivot change and product count

See `E40-ARITHMETIC-EVEN-BOUNDARY.md` for P, Q, Pbar, D, G and the old triangular solve. In E35 odd raw leg B, edge(i,j) slots 3 and 10 are the **same** form `π(i,j)=Y₁(i,j)+Y₂(j,i)−Γ`. On a real i outside S₀ and h in S₁, the signed lower row copies in the projected B factors are perturbed only at row h. The resulting derivative is

```
δπ(i,h) = −D_h−Pbar_hi−G,   G=3δΓ.
δπ(2,0) = −G.
```

Use `Y₁(i,h)=X₁(i,h)+b_h`, `Y₂(h,i)=X₂(h,i)−a_i`, `b_h=X₃(h,h)−Γ` and `a_i=Γ−X₀(i,i)`. Then `π(i,h)=X₁(i,h)+X₂(h,i)+X₃(h,h)+X₀(i,i)−3Γ`. The four X increments are respectively `0,−P_hi,Q_hh,0`; the same four are zero for `(i,h)=(2,0)`. This is also checked coefficientwise by independent exact elimination on the physical view; the source formula for the edge and the fallback portable verification are below.

Thus replace the old `q_Γ` equation by `G=q_π(2,0)`, and for each h in S₁ and i outside S₀, i≠0 and `(h,i)≠(3,2)`, replace the unbarred real B cube equation by `Pbar_hi=q_π(i,h)−D_h−G`; here each q is the form before the new B completion. `D₃=q⁺₃₂` is untouched; the other D use unchanged gap and barred equations. All other equations of the previous triangular solve are unchanged, including selected-index recursions using the newly determined Pbar entries. This proves independence and existence on the same full B physical row space. Since only the row-fill rule changes, the underlying matrix multiplication tensor remains exactly the same.

The replacement costs one previously zeroed product per new pivot (or fewer if an old zero persists); it makes both slots 3 and 10 zero. Both lie outside the old E35 mask and preserved A/C zero lists: their row index i is outside S₀, so not an A shear case; the incoming C shear concerns slots 1/6 only, the directed-pair C correction concerns slots 4/11 with both ends selected, and these two tags are not cubic or point-support tags. For π(2,0), neither endpoint is selected; the clean A special anchor only removes slots 4/11 of edge(1,2). The B-other-axis boundary zeros are on A/C, not affected by the new fill; the complete B step already allows arbitrary increments in each full physical row, so its protected zeros are all invariant in this row space except those supplied by the specified pivot equations. E38/E41 cubic edits are also disjoint from these removals and reversals: they use only selected-edge slots 2/7 and pure selected triples, whereas the exchanged B cube pivots contain anchor 1 or 2, outside S₀. The clean A dependent edge(0,h),slot7 also remains disjoint and unchanged. There are one common π and `ℓ(d−k−1)−1` incoming π pivots, proving the bound.

## Reproduction and checked fixtures

Use `compile_E39_AB_double.py --fast --clean --pi --archive ../astra-E/<E40-complete-certificate>` and add `--cubic --second-cubic` where applicable. Independent exact coefficient and noncommuting-block verifier is `./verify_ref.run <archive>`.

| Shape | Comparable previous products | E42 products | E42 linear gates | Exact Brent equalities, all passed |
| --- | ---: | ---: | ---: | ---: |
| 31×31×33 | 14,558 | 14,544 | 118,296 | 1,005,714,369 |
| 29×29×33 | 14,158 | 14,122 | 114,818 | 770,229,009 |

Both archives (`*_Q_E40-pi-clean.txt.gz`) have 3 independent exact noncommuting 2×2 block trials; logs beside them preserve denominator, integer bound, and zero residual. The second fixture includes both cubic moves, symbolic replay of all relevant pair rows, and actual dense Q evaluations. Addition/subtraction and nonunit constant scaling are charged as one gate each; sign and reuse are free. Counts are straight-line operation upper bounds, not runtime.

Closure comparison and full benchmark scope are in `compare_E42_pi_closure.py` and its result, never a literature-wide claim. No data leaves this project folder.
