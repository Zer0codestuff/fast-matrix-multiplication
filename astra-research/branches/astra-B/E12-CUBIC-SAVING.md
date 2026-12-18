# E12 in standard basis: a uniform 7r − d³ + 42d² + 666d − 136 linear bound

For d≥13, m=d−6, r=(8d³+36d²−83d−42)/3 and shape ⟨2d−5,2d,2d⟩ over Q, this exact construction costs r bilinear products and no more than
```
7r − d³ + 42d² + 666d − 136
```
linear operations, asymptotically **(53/8)r + O(d²)** rather than 7r+O(d²). The same certified E12 products/tensor are retained. The model counts each add/subtraction and each nonunit rational scaling, not signs/aliases or coefficient compilation; it neither claims optimality nor measures runtime.

## Cross-triangle reuse: eight forms in 15, with two extra tables per leg

The two twisted triples and two cubes of a directed ordinary triangle give the same set of eight projective forms in all three legs, just permuted. Number arcs in cyclic vertex order 0,1,2. A signed digit ±1,…,±4 denotes one signed Y colour on that arc; digit 0 denotes no value. Free overall sign canonicalizes the first nonzero digit to positive. The eight target states in any phase are
```
(1,-3,-2) (2,-1,3) (3,2,-1) (1,1,1)
(4,-2,-3) (3,-4,2) (2,3,-4) (4,4,4).
```
One way to independently obtain the 15-step program is the exact Steiner dynamic program in e12_cube_steiner.py. Connect projective states if representatives differ in one digit. Charge one gate to add the corresponding signed one-arc delta, or zero when both states have at most one nonzero entry. All edge deltas are available before the triangle stage. The certificate for phase 0 rooted at (0,0,0) is explicitly reused for all three phases (the target sets agree). Each tree edge provides the linear identity “new state = ± old state + signed one-arc delta”; the verifier does not rely on an optimizer's assertion for its cost. There are exactly fifteen paid edges. The optimal value within this single-state/one-arc-transition model is 15, separate from the unrestricted linear circuit complexity.

The template needs only these five types of two-colour signed values at an arc, up to free sign:
```
Y0+Y1, Y1+Y3, Y1−Y2, Y0+Y2, Y0−Y3.
```
The first, second and fourth are shared with the directed edge layer. Only two new values per ordinary directed arc and leg cost anything. The E12 phase-0 cubic correction is already folded into the Y entry on an ordinary pair; the template is valid without change for these adjusted entries. On each of the 2*C(m,3) directed cycles, each of the three legs saves one gate over eight two-gate sums, paying 6m(m−1) extra precomputations total. Net reduction relative to the sharpened two-add-per-term baseline is m(m−1)(m−8), whose leading term is d³. This does not conflict with the isolated cube optimum of 16: the one-arc differences are now shared among many cubes.

## Three quadratic and linear budget sharpenings

Start at the independently checked 7r+64d²+813d−705 ledger, E12-FUSED-PARAMETRIC-BOUND.md.

1. For the edge lane 2(Y3(j,i)+g−H(3,i,j)), write it as `2Y3(j,i)+O3(i)−R3(j)`, where R is the unhalved weighted row sum and O3(i)=2g−C3(i) with C the unhalved weighted column sum. The analogous identity holds for colour 0. Shifted g_T simply uses a second offset variant. The two directed special signals still cost three operations each, but one no longer constructs pairwise H on ordinary or exceptional real-real pairs. The four row/col tables cost 4(d+1)²; the border/centre’s remaining H take 8d+4; the edge offsets cost ≤4d+2 in phase 0/2 or ≤2d+1 in phase 1. Relative to the three old 8(d+1)² H budgets this subtracts 12d²−10d−5 operations.
2. Share cd=Y2+Y3, bd=Y1+Y3, ac=Y0+Y2 and ab=Y0+Y1 per direction. The two residual edge forms involving all four entries reuse bd from the reverse direction plus ac from this one, or ab from the reverse direction plus cd from this one, then add the appropriate u. The directed set costs 4+2+2+2+3+3=16 operations per leg (the 2s are for pi and two residuals; the 3s for the main special updates), versus 24 per full arc with the original per-arc exception. Holding full sets even at the short exceptional arc bounds the overall change by −24d²+24d+12.
3. For each distinct interior pair, in the fused formulas let G=A_ij+F_i and use Y0=G+U, Y3=U−W, Y2=−U, Y1=bd−Y3 where bd=B_ij−G. Already cd=−W, ac=G, ab=B_ij+W. The full adjusted Y and the four edge pairs cost 9 instead of 8+4. The two additional template differences are `bd+W` and `G+W`, exactly one add each as budgeted separately. This saves three per distinct interior directed pair and leg, −9(d−1)(d−2) total. The precomputed Y correction applied to beta simply changes U, not G/W or this identity.

The three refinements give 7r+19d²+874d−706 before template and adjoint changes. Unlike a fitted polynomial, the bound counts actual explicit operations per case.

## Defer the common t=d−2 weight in the transpose

Every triangle or cube containing the synthetic vertex has product weight ±t. In the **third-factor adjoint**, route the contributions of this class using free signs and mark them as requiring t instead of scaling each independent product. Route through the transpose of the local three-edge form and any degree-0/1 pivot addition. As soon as they meet at a Y or precomputed shifted-Y entry, add these contributions and apply t once. Partitioning the accumulation fan-in by the class and combining again preserves the total number of additions versus naively scaling inputs at the start; for this uniform upper-bound proof all per-term triangle expressions were counted independently, so no shared prefix needs duplicating. There are ≤4d(d−1)+8d Y entries (real offdiagonal and the two synthetic directions), ≤4m third-leg shifted entries, and at most six cached degree-0/1 pivot multiples. The preceding budget allowed 8d(d−1) product scales in this class. Thus the guaranteed saving is at least 4d²−16d+18. This construction may incur fewer scales in practice because some inputs already coincide.

Combining this with the three quadratic refinements and the template saves precisely the stated polynomial upper bound. The new implementation has addition-CSE and sign aliases in addition to the proof; measured exact circuit counts can therefore be smaller.

## Executable verification on the Mac

```
python3 -B e12_cube_steiner.py
python3 -B e12_circuit.py 13
python3 -B e12_circuit.py 25
```

The exact sparse symbolic fill plans are E12-FILL-PLANS.json. `export_e12_fill_plans.py` reproduces them from Q(m) using the existing local SymPy/FLINT environment (see the preceding note). The compiler specializes the plans, uses the adjusted Y formulas, evaluates the signed trie of local template gates, and runs an independently constructed weighted adjoint for the third leg. Its default tests compare three dense rational products using ordinary transpose as well as the deferred-scaling circuit, and compare every individual product under a separate dense trilinear contraction with the pinned orbit-native E12 archive on supported sizes. This verifies the compiler's implementation; the E12 symbolic identity and substitution above supply the guarantee for all d≥13.

| d | Shape | Products | Measured additions + scales | Proven upper | Individual product replay |
|---:|:---|---:|---:|---:|---:|
| 13 | 21×26×26 | 7,513 | 61,931 | 66,014 | 7,513 |
| 25 | 45×50×50 | 48,461 | 358,605 | 366,366 | 48,461 |

The d13 instance does not beat the independently optimized fixed-d13 circuit; the new statement improves the scaling of the whole E12 family.
