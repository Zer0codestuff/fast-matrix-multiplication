# E38: uniform multishear extension, with two cubic triangle eliminations

All tensor ranks are upper bounds over Q. Set d≥5, 1≤k≤d−4 and pick S={3}+k−1 ordinary vertices from {4,…,d−2}. Starting from E35's strong two-defect-cut scheme of format (2d,2d,2d+1), use the same explicit fill as in branch B's E35-ODD-ARITHMETIC.md. Then on the first shared axis remove all directions e_(d+j)−e_d, j∈S: in factor A set each row d+j to the input row d, and in factor C set every column d+j to zero. This is an exact complementary choice of primal/dual spaces: the row transfers and column deletions commute. The remaining matrix multiplication format is (2d−k,2d,2d+1).

## Structural product zeros

Use the raw pinned tag convention of E35 (edge shifts 0…11, column shifts 0…5, vertex shifts 0…5, boundary shifts 0…27). The two-mode raw map coefficients are in Q(m), m=d−5. Uniform A zeros for a selected ordinary j are edge(j,i) slots 0 and 3, column(j,i) slot4, vertex(j) slots 1 and3, and boundary(j) slot15; edge i is any different real vertex, column i can also be the extra D=d. At j=3 additionally tri(0,2,3) bar1 drops. C zeros for selected j are edge(i,j) slots 1 and6, except edge(0,j),1 already removed in E35; vertex(j) slots1,2,4,5 and boundary(j) slots23,27. Each singleton therefore has 5d+3 zeros (5d+4 for j=3), with one A/C overlap at vertex(j) slot1. These singleton cohorts are mutually disjoint. Each unordered selected pair {i,j} kills four new C edge slots, (i,j) and (j,i) in slots4 and11. If the pair contains 3 and the other vertex is j, it additionally kills A tri(j,2,3) bar1. All pair cohorts are disjoint from each other and the singles. This gives
    k(5d+4)+2k(k−1)
guaranteed zeros, without assuming these are all possible zeros. E37_odd_shear_symbolic.py and E38_odd_multi_shear_symbolic.py checked 6,859 + 12,341 exact Q(m) coefficient types. Formal indices for absent equality patterns can simply be omitted; no denominator has an integer pole in the stated d domain. The four large orbit scopes retain the E35 gamma at pair (2,3); an arbitrary set S need not get this exact same count.

## Extra cubic product drops

In factor C and for every selected j, the deleted adapted lower column implies X0(i,j)+X1(i,j)=X2(i,j)+X3(i,j)=0 for all i. The E35 star fill has F_j=Y2(0,j)+Y3(0,j)=0, so a_j+b_j=0. Consequently C's colours on any incoming edge to a selected vertex are (a,−a,c,−c).

For each cyclic orientation of every fully selected triple, there is one B⊗C identity in 14 terms: subtract both cube terms, add all six oriented triangle terms (three rotations and two bars), and add edge slots2 and7 of each of the three directed edges. Identity verified with B's directed-edge colours all freely independent and C satisfying only the displayed two-colour restriction. Raw ±1 coefficients, 48 coefficient rows per orientation; exact matrix rank 13. E38_odd_multishear_cubic_pair_identity.py and .json are standalone exact reproduction. With zero, one, or two vertices selected the analogous 28-column two-orientation panel has full column rank in these formal coordinates. Remove a distinct bar1 triangle product for each orientation of each triple. Every other triangle tag in its identity has those same three vertices; edge terms may be shared, but updates affect only A, so no relation's B⊗C factors change. Thus all eliminations work simultaneously.

Result:
    R_Q(2d−k,2d,2d+1) ≤ Rodd(2d+1)−4d(d+1)−6d−2−k(5d+4)−2k(k−1)−2 C(k,3).
These cubic relations use exclusively tags whose vertex set is contained in the selected triple. Therefore branch B's separately established A-only completion with pivots on cubes including vertex0 can be composed without collision.

## Reproducible small and medium witnesses, scoped comparisons

- d16 k3: 29×32×33/14,487, uncompressed SHA 83cfc7f2dab92ea8ad4f586df2c5c9de91887d6bb21463ed91964406afcdc44a, all 937,829,376 Brent coefficients and three exact block trials passed. Prior same shear-quadratic baseline rank14,489. Capsule recipes E38_odd_multi_shear.py, E38_odd_cubic_specialize.py, E38_odd_pair_span_materialize.py.
- d29 k5: 53×58×59/76,452, uncompressed SHA cc869688ca812dbf946f5cf7ca4c840e808bebaebd686683f028be2959141a58. Old same format 76,472, 20 verified relations /11,184 expanded exact pair coefficient checks. Master full verifier log adjacent to the file.
- The strict cap128 comparison that already includes E38 quadratic and the older C/A families sees 2,393 additional improved formats, 57 directly. E.g. 46×52×53 55,869→55,829 and 52×58×59 76,303→76,263; largest scoped derived gain 82×91×94 276,990→276,850. See compare_E38_cubic_expanded_closure.py / E38-cubic-expanded-closure-cap128.json. This comparison excludes the subsequent branch B multirow result. No tensor-power exponent change or worldwide record claimed.
