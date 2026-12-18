# Exact arithmetic portfolio under crop and arbitrary axis splits

Over Q, count each binary add/sub, rational nonunit scale, and bilinear product once. Permutations, copies and signs are free. Fix an outer matrix multiplication format (m,n,p); perform operations on b×b blocks, and do the r block products classically. If the outer circuit has r products and ℓ linear gates, its scalar count is
```
b²[(2b−1)r + ℓ].
```
It is useful to add the shape-dependent constant mp b². Define S=ℓ+mp and k_b=(2b−1)r+S. Then:

1. **S is invariant under reorientation of a fixed witness.** Treat the decomposition as three direct maps, place rational product weights in one direct map, and transpose the factor that is to be output. Reversing a live DAG with a two-input gates, s scalar gates, n distinct active inputs and r output roots costs a+r−n additions: there are 2a+s+r incoming contributions to be collected at n+a+s nodes. The same scalars are reused. The original weights may already be implemented as part of the output adjoint; reverse that adjoint first before choosing the new orientation. Live inputs and output terms are ensured by the tensor identity, or unused terms are discarded. Thus S is the sum of the three direct linear costs plus r; coordinate permutations do not change it.
2. **(r,S) adds under any one-axis split.** In an output-axis split, output coordinates concatenate, so both r and ℓ sum and the children's mp counts sum to the parent's. In an inner-axis split the two equal-size output arrays must be added coordinatewise, which costs mp, exactly the extra mp included in the two children's S.
3. **(r,S) is a valid crop bound.** Embed the smaller matrices by zeros, and restrict the trilinear form on all three paired axes. Specialize the three direct DAGs by zero substitution, possibly discarding newly dead products. Neither r nor the direct gate count grows; we conservatively charge the original pair (r,S). Cropping a split tree can be pushed entirely into its leaves because intersection with each axis split gives an empty, one-sided, or two-sided split. This gives a specified constructive charge, not the least cost of the specialized DAG. Recompiling the specialized coefficients can improve it.

The recurrence on sorted shapes takes the minimum of the classical charge 2b mnp, all feasible seed-crop charges, and all one-axis splits. Splits reduce at least one dimension and canonically sort each child; sorted coordinatewise domination is precisely the condition for assigning seed dimensions under permutations. Thus ascending lexicographic traversal is acyclic. The algorithm is exhaustive for *these seeds and charges plus this grammar*. Neither global circuit optimality, best literature-wide counts, nor measured runtime is implied. Smaller caps intentionally discard seeds exceeding the cap, even if a crop of one might fit.

## Local data

402 feasible seeds at cap 128, including all proved in-range Q formulas E12, E20, C26, C27; finite specialized circuits; the exact E20 39×43×53 mixed circuits; and the same base Winograd, rank-48, Smirnov, Orly and staged Kronecker comparator in both runs. The comparator does not include every published fast algorithm. It does include all Winograd/rank-48 block sequences at powers of two up to the cap, with explicit per-leg staged costs. The two rectangular archive leaves use valid direct sparse costs. Read the seed metadata for provenance of each run.

| Classical square leaf side b | Formats improved over the fixed comparator, of 357,760 | Largest normalized saving |
|---:|---:|---:|
| 1 | 0 | 0 |
| 2 | 4,627 | 274,015 |
| 3 | 59,454 | 1,067,278 |
| 4 | 96,797 | 1,617,628 |
| 5 | 129,560 | 2,135,026 |
| 7 | 184,719 | 3,103,254 |
| 12 | 231,142 | 5,396,924 |

Examples on exactly the same physical format and block size for each candidate/reference pair:

- Outer 118³, b=2: 24,543,604 vs 25,639,664 scalar operations (4.275% lower). Use E12 d59 (113×118×118) and classical remaining width 5.
- Outer 111×117×117, b=3: 61,634,799 vs 71,240,301 (13.483% lower). Use E12 d58 (111×116×116) with two classical border strips.
- Native E20 77×82×81, b=3: 21,955,986 vs 23,209,695 (5.402% lower). The same native scheme at b=2 beats classical for that format, **but not the stronger staged comparator**.
- 39×43×53, b=4: 9,524,224 vs 9,877,584 (3.577% lower), using the mixed (44,667 products, 282,595 linears) witness. At b=12 the lower-rank (41,867 products, 346,227 linears) witness wins and beats the comparator by 14.435%.

Reproduce on the Mac from this directory:
```sh
c++ -O3 -std=c++20 arithmetic_crop_split.cpp -o arithmetic_crop_split.run
python3 -B arithmetic_crop_split.py --cap 128
```
The Python harness separately replays each saved witness tree, checks every seed crop/split geometry and reconstructs its exact normalized integer score. The DP itself never does rational tensor testing; all seed upper bounds come from the specified independent constructors and coefficient checks. No external publication.

## Physical formats with adaptive square and rectangular tiles

A stricter comparator can vary the tile shape in *every* split leaf. Tensor a witness's three direct maps, with linears (D_0,D_1,D_2), with a classical (x×y×z) product. Then (r'=xyzr) and its normalized scalar cost is (2r'+xyD_0+yzD_1+zxD_2). If a seed has only the symmetric upper bound, use (max(xy,yz,zx)(S-r)) for its weighted direct cost. The equality for known per-leg counts follows by applying each outer linear map independently to each entry of the rectangular tile. Coordinate permutations and transposition still compose exactly. The DP itself now runs with scalar leaves on the inflated seed formats.

Allowing all square tile sides that fit the cap and rectangular tile sides 2..12 with aspect ratio at most 2 strengthens both sides. At cap256 the historical E20/E12/C26/C27 early seeds alone did **not** beat this much stronger anisotropic reference; the older cap128 fixed-square claims remain within their narrower scope only. The exact d20 E12+C17 gauge refinement (25,565 products +190,708 linears) beats it on 74 of 2,829,056 physical formats. One example, 210×240×240: 16,989,228 vs 17,117,280 scalar operations, 128,052 saved (0.748%). The number of improved formats remains 74 after adding the B60 seeds available at this run. This comparison still excludes algorithms outside the pinned seed grammar and is not a timing benchmark. Saved witness and source metadata: ARITHMETIC-CROP-SPLIT-B60-ANISOTROPIC-N256.json.gz.
