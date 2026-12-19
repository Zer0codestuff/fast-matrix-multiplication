# Cross-group channel transfer in a rational p7 tail

The 2×4×7 / 46 Perminov seed splits into 23 common-A pairs. Normalize each first matrix to `a_g`. Fix the two other physical block allocation profiles and a rational p7 paired gauge. Restrict its missing axis to a distinguished five-dimensional prefix. The remaining grouped outer channel contraction is a matrix `D_g` of size 20×10, rank at most two, and the complete high-band tensor is `Σ_g a_g ⊗ D_g`. The low (all-seven-directions) bands are unchanged.

## Exact move

Suppose `D_p=L_p R_p` is a full-rank factorization of local rank q. Choose column x and column y with `yᵀ x≠0`. Define `T=(L_p x)(yᵀ R_p)/(yᵀ x)`. Subtracting T from the pivot lowers its rank by one because the middle matrix becomes the rank-(q−1) projector `I−xyᵀ/(yᵀ x)`.

Choose receiving groups with an exact relation `a_p=Σ_g λ_g a_g` and add `λ_g T` in each receiving group. The high tensor is unchanged, with all scalar factors in Q and no exchange of multiplication order. A sufficient condition for no rank increase in a receiver is `L_p x` in its column space OR `yᵀ R_p` in its row space; that follows by expressing the update in its fixed basis. If the receiver instead increases by one, the implementation permits one such cheaper step after exact rank and price verification. In all cases it checks physical support caps separately: no transfer may require an A or B local dimension larger than the one priced. For q≤2, a receiver's membership conditions are lines, zero, or the full projective ambient space, so all relevant incidence cells are represented by the finite union of lines and two generic rays for each side.

This changes actual high-band dyads between different common-A groups; it is not gauge support deletion or a rank factorization of a single group. It is an application of ordinary tensor linear-relation substitution to this grouped high-band setting, not a claim of priority for the algebraic pattern.

## Matched exact fixture

Use the basis of F37 index46 and the same A/B allocations and gauges as D67 for 46×92×82: `(23,23)/(24,24,22,22)/(12,12,12,12,12,11,11)`. Earlier independent channel compression alone costs 141,473 in this exact chart; the strongest separately priced nontransfer chart in D72 was 140,823. The two transfers cost 420 and 287 fewer products, giving 140,766. This is 57 fewer than that named strongest nontransfer construction, or 707 fewer than the exact same chart before transfers. A still wider measured algorithm portfolio may improve these comparisons.

With original 0-based group order:

- Pivot group 9 `[10,20]`, `a9=a12+a17`, local high rank 2→1. Both receivers stay at rank two.
- Pivot group 18 `[31,36]`, `a18=a6−a10`, local high rank 1→0. Both receivers stay at rank two.

F40 stores all factors and verifies all eight A-coordinate matrix identities for the updates over Q. F42 separately verifies all 3,136 low outer coefficients and all 1,600 transformed high outer coefficients (40 expected nonzeros). Each physical group uses a complete exact FMMQ1 leaf from the pinned five-type palette. The physical maps keep each low band separate, then embed the replacement high factors from the same rational coefficient identity. The compilers, certificate and witness stay on the Mac; no upload or publication.

## Uniform consequence and scope

Let c≥4, s=2c+1. Use the same normalized gauges and exact high tensor, now with `(s,s)/(s+1,s+1,s−1,s−1)/(c+1,c+1,c+1,c+1,c+1,c,c)`. The resulting target is `(4c+2,8c+4,7c+5)`. The support-cap checks and all small scalar outer/high coefficients are unchanged when c changes, since only the distinctions of the widths matter. The grouped shape inventory after substitution is:

| Local shape | Count |
|---|---:|
| (s,s+1,s+1) | 10 |
| (s,s+1,s) | 2 |
| permutations of (s−1,s,s+1) | 5 |
| (s,s−1,s) | 4 |
| (s,s−1,s−1) | 2 |

Before substitution, one leaf `(s,s−1,s−1)` was instead `(s,s−1,s+1)` and all other costs agree as a multiset. The exact in-family saving is therefore the price gap for those two leaves. For one explicit uniform choice, use the proved primary even `R_e(2c+2)−7(c+1)` upper bound for the first two rows (pad the second), strong E35 R₁ for row four and R₂ for row five, and `R₂ + 7c²+4c` for row three by splitting the appended width two into c² Strassen blocks and c classical 2×1×2 blocks. Then every c≥4 has the constructive rank bound

`184 c³/3 + 437 c² + 1922 c/3 + 291`.

The very same palette and pre-transfer chart costs `7c²+4c` more. This is an upper-bound improvement within this recipe, not a global closure claim. At c=11, individually tighter verified leaves give the separate 140,766 witness above instead of 141,850 from the simple uniform formula.

### Finished physical archive

The nominal 140,766 leaf terms specialize to **140,762 nonzero terms**. Each of groups `[11,17]` and `[19,45]` loses two provably zero sparse factors after physical embedding. The authoritative archive is `46x92x82_m140762_Q_F42-cross-group-channel.txt.gz`, SHA-256 of uncompressed FMMQ1 `d1fed3b38a42563de8cacd764692cd0c7a31f12c55773d18a7e27780d409cf9d`. All low and high outer identities and all five exact local leaf tensors checked. D separately rebuilt all 23 high matrices and verified both transfers and the transformed crop constraints. D72's 140,823 comparator is a direct constructive bound in the compared palette, not a global optimum.

### Arbitrary positive repeat depth

More generally pick positive `a`, `1≤x<y`, `c≥1`, `q≥1`, and physical widths `(a,a)/(y,y,x,x)/(c+q repeated five,c repeated twice)`. Target orientation `(2a,2x+2y,7c+5q)`. Each of the q higher offsets uses the identical audited high tensor and exact transfers independently. With `R` an available exact leaf price, the grouped bound is

`2R(a,x,2c)+4R(a,x,2c+q)+4R(a,x,2c+2q)+R(a,y,2c)+2R(a,y,2c+q)+10R(a,y,2c+2q)`.

The precursor same-gauge same-leaf inventory transfers one occurrence from `R(a,x,2c)` to `R(a,x,2c+2q)`, so the in-chart saving is the difference of these two exact leaf prices. F44 priced 3,100,032 such assignments over 61,431 target shapes up to cap96, after ordinary closure of the previous homogeneous/F08/F14 and notable exact project bounds plus all F37 profiles on the same A/B pattern; 146 improved direct and 329 improved after ordinary closure. This is a finite comparison, not every possible isotropy or adaptive leaf choice. At `(a,x,y,c,q)=(23,21,22,1,10)`, the highest table gain was 99,106→97,197 on sorted shape (46,57,86). The separately materialized run uses a slightly weaker pinned 5,325-product leaf rather than an unmaterialized table entry 5,316, so its nominal recipe is at most 97,233. Exact zero factors, if any, are counted only after physical compilation.

### Finalized physical masked continuation

Using the exact Sidebottom leaves 5,316 and 5,235 (pinned commit `a39a5b6cb900de9a6f461277a1b99b5418b37bcd`, official factor hashes checked, all leaf Brent rows plus blocks exact), the final F65 constructions are:

| Orientation | Q products | Matched public 2×4×5/r34 exact coordinate-packed control | Saved |
|---|---:|---:|---:|
| 46×86×57 | 97,125 | 97,861 | 736 |
| 46×84×57 | 96,258 | 96,306 | 48 |

These controls enumerate all positive two-level coordinate widths and optimal disjoint grouping for the same public r34 outer source, but are not every possible Q gauge or a global benchmark. The archive raw SHA-256 values are `2b425a6a16d79e6b38632a0b6cd5f94f68a43fbe465e8b9d66dac93094469213` and `7fa89f30b383d3a3532ec4b66042d984ed7db50f26a17dc85f3d40a0ad6b9b03`. Independent direct sparse-scatter replays matched *every* product row, all exact normalized factor entries and weights. Both use exact low/high outer coefficient identities (3,136 and 1,600 cases) and six exact stock or specialized local leaves. F52/F59 verified four exact masked leaf identities, each on 123,921,424 masked Brent coefficients plus 3 noncommuting block tests. The single-row B masks drop 43 and 29 of a fixed 5,413-term E35 source under separable basis changes, and F57 proves these maxima within that restrictive source/isotropy class. The corresponding two-row masks drop 79 and 58, without an optimality claim there. No full-size flat Brent sweep was required for these compositional proofs.
