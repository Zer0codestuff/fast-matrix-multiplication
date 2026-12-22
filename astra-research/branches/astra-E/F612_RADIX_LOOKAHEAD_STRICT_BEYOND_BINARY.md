# F612. Physical lookahead speeds exact masked multiplication in radices 3 and 4

This is a transferable support-routing principle, not just a binary XOR identity. In radix 3 (Laderman), and separately radix 4 (Strassen tensor squared), it strictly improves asymptotic exact computation on infinitely many natural physical mask families. Each comparison is against the **exact optimum** of arbitrary adaptive conventional radix-b recursion with the specified dense catalogue, even including every rational axis-sandwich gauge and role symmetry of the catalogue's full stencils. It is not a bound for unrestricted sparse-rank, all exact local stencils over Q, or dense omega.

## 1. Radix-independent exposed-term construction

Let an exact b×b matrix multiplication stencil have R actual weighted products and a distinguished term in which the three coefficient matrices A, B and C in trace order all have rank one, the trace of their ordered product is nonzero, and each factor projective line occurs only in that slot on its leg. Independent invertible basis changes on the three indices put that term in the coordinate singleton E00 on all three legs simultaneously. Indeed, on each index space select as first basis vector the rank-one image of the outgoing coefficient matrix, and complement it by the kernel of the preceding coefficient matrix's row covector. The trace nonzero condition makes those complements direct. The associated sandwich action on coefficient matrices is cyclic left/right inverse, and preserves the multiplication tensor. No other term then has an E00-only factor on any leg by projective uniqueness. One can of course use an explicitly exposed stencil without any rational coordinate transformations.

Write each physical index in radix b. Fix pair markers (0,0) on A, (b−1,0) on B, and (b−1,b−1) on C, in trace order A(i,k), B(k,j), C(j,i). These events are mutually incompatible for one shared physical digit triple. In each leg's input/output coordinate mask forbid a run of L≥2 identical occurrences of its marker anywhere in the digit word. Every index value on any axis lies in some valid multiplication monomial: independently at each digit choose the other two labels avoiding all three marker events. For b≥3 the union excludes at most 2b+1<b² choices when one index is fixed. The masks are on ordinary matrix entries and no cancellations or dummy products are inserted.

The state r is a common incoming run length already read (0≤r<L). If r<L−1, change the algorithmic block label on each of the three indices from physical digit x₀ to a=x₀−x₁ mod b, retaining the actual within-block suffix beginning at x₁. Its inverse is x₀=a+x₁ mod b, so this is a genuine bijective physical reindexing at a call. It may be different in another call while the child matrices passed by the parent remain on genuine physical suffix indices. Use the exposed full stencil. If a leg's suffix starts with its marker, its two physical pair digits coincide exactly when its supported algorithmic digit pair is (0,0). Thus the E00-only term passes phase r+1 on all three legs. For each of the other products, each factor has a supported nonzero algorithmic pair, so that factor's union suffix support resets to r=0. Distinct supported algorithmic coordinates use disjoint physical variables; the support union is exact. If the suffix already starts unmarked, the existing prior run cannot inhibit it. This argument needs r<L−1 to avoid disallowing the first digit alone when r+1=L.

At r=L−1 use no lookahead, and use an exact local **projected** stencil of T products for the radix-b trace tensor with the three flagged coordinates removed. Every such surviving local factor avoids the marker on its leg and all its children reset. As a basic construction, classical projection has T=b³−3b, since the marker events are mutually incompatible; an independently found projected stencil may give smaller T. Already for any seed whose three marked rays can be attained in separate slots under some compatible gauge, projection of that gauge gives T≤R−3. The numbers used below are stricter, T<R−3.

For m≥2 digits, the exact product-cost recurrence is

    A_(r,m)=(R−1) A_(0,m−1)+A_(r+1,m−1)  for r<L−1,
    A_(L−1,m)=T A_(0,m−1).

Finite terminal m=1 uses a mask-correct base with no fictitious next digit. Every phase is nonzero, and the irreducible recurrence yields Θ(aᵐ), where a is the unique positive root >1 of

    1 = (R−1) sum_(j=1..L−1) a^(−j) + T a^(−L).
    a^(L+1)−R a^L+(R−1−T)a+T=0.

The second equation has the extraneous root 1. Outer fixed costs O(n²) do not dominate because a>b² in our two applications. The concrete stencils here have integer coefficients, so the upper algorithm applies over associative coefficient rings with ordered products and central integer scalars, as well as over Q.

## 2. A complete ordinary gauge baseline and analytic all-L separation

Ordinary recursion means fixed physical most-significant digit split, propagating exact support projection, with arbitrary history-, size- and state-dependent use of all rational axis-sandwich transforms and role symmetries of these exact stencils:
- b=3: original Laderman rank-23 and classical; also every one of the separately verified 102 rank-23 checked local archive rows/formulas.
- b=4: the fixed Strassen tensor square rank-49 and classical. This includes all GL₄(Q) sandwiches, not just product GL₂ gauges. It does not include arbitrary distinct gauges inside each of the seven internal tensor-square calls except if their flattened stencil is one of these sandwiches.

For both concrete base stencils, the complete gauge flag lists are exactly the eight histograms with 0 or 1 singly marked slot for each leg, independently, and all other slots unmarked. There is no slot with two markers. This can be computed without searching numeric basis matrices:

- Under a cyclic sandwich, a fixed rank-one marker tests equality to an image projective ray on its outgoing axis and a covector ray on its incoming axis. Each tested ray that matches something comes from a finite rank-one factor list. Include also a wildcard for all unlisted rays.
- On a shared axis the two marker indices differ, so the chosen ray/covector must pair to zero. Conversely any such nonzero ray and covector can be extended to a basis realizing this prescribed slot and dual slot: put the specified ray in the first prescribed basis column, choose a vector pairing to 1 in the other prescribed column, and fill remaining columns inside the covector kernel. When a ray is wildcard, in b≥3 the relevant annihilator has dimension at least 2 over Q and one can avoid any finite ray list. Thus even the wildcard cases are realizable, not overcounts.
- Enumerate the finite pairs per axis and combine the three tests per term. F611 performs exact rational projectivization, obtaining 28×33×23 coordinate-pair choices for Laderman and 64³ for Strassen square. Roles permute the flags, covered by S₃. All eight outcomes, in particular the all-three-singletons-on-distinct-terms histogram S, are attained. F613 independently computes the rank-one factors and simultaneous flags with term bitsets for 102 pinned checked local ternary exact stencils, verifies all their coefficients, and finds no new histogram.
- For classical even arbitrary rational sandwiches do not improve the canonical histogram: each leg can match the marker in at most b slots, and each slot cannot carry two because the shared consecutive rank-one factors contract nontrivially while these two marker rays pair to zero. The literal classical stencil attains all b slots per leg (disjoint), dominating its strict subsets when marker weights lie at most 1.

Starting the ordinary algorithm from the unrestricted physical initial state, at most one leg ever has a nonzero run age. Denote state zero by weight 1 and a sole age r by weight v_r, common to all legs. The all-three adapted histogram S always holds R−3 reset children. Let b₀ be the root in (a,R) of

    b₀^(L+1)−R b₀^L+2b₀+R−3=0.

Such a root exists: at a the difference between this polynomial and the lookahead polynomial is (T−(R−3))(a−1)<0, and the value at R is positive. Define v₁=(b₀−R+3)/3, define v_(L−1)=(R−3+2v₁)/b₀ by backwards tail, and use b₀ v_r=R−3+2v₁+v_(r+1) for the other positive ages. For L=2 the two definitions of v₁ agree; in general compatibility is exactly the displayed polynomial, since v₁=(R−3+2v₁)(1−b₀^(−(L−1)))/(b₀−1). The positive weights lie in ((R−3)/R,1): backwards iteration starts above the lower endpoint and is increasing toward the equilibrium (2b₀+R−3)/(3(b₀−1))>1, with maximum among the actual ages v₁<1. Hence S is cheapest among all gauge variants (replacing a marked product by a reset product can only increase cost). At saturation a marked leg's child is removed and has weight 0. If z is the sum of the three child weights associated with separate marks (using this 0 convention), the canonical classical row costs b³−3b+bz vs R−3+z for S. The difference is −2+2z>0 for b=3 (always z≥2 min v_r), and 6+3z>0 for b=4. Thus S is optimal at all phases, with equality in all b₀-weight equations and a positive lower bound for every allowed row, regardless of history. Positive terminal costs then yield exact optimal Θ(b₀ᵐ). Irreducibility of the S policy gives uniqueness of b₀ in the indicated interval.

## 3. Concrete instances and reproduction

| radix | full stencil R | saturation T | lookahead exponent at L=2 | conventional matched optimum at L=2 |
|---|---:|---:|---:|---:|
| 3 | 23 (Laderman) | 18 (classical projected) | 2.8456938320510 | 2.8490632062019 |
| 4 | 49 (Strassen²) | 44 (projected F593) | 2.8058783178692 | 2.8064700343582 |

Laderman's unique exposed term in the chosen coordinates is slot 22. For Strassen², take the product of the exposed 2×2 term with itself, and the 44-term saturation stencil is exactly F593 phase 0, whose physical projected mask is this radix-4 one. F609 independently checks 729+729 and 4,096+4,096 coefficient identities and isolated projective requirements; F612 replays actual suffix arithmetic through signed inputs for L=2,3,4 in both radices (7,371+39,312 masked outputs), and exact root bracket separation for every L=2..31. The analytic inequalities above establish all L; the finite computation does not substitute for them.

Seed sources: [Laderman 1976](https://doi.org/10.1090/S0002-9904-1976-13988-2), [de Groote 1978](https://doi.org/10.1016/0304-3975(78)90045-2) for binary rank-seven context, and F593 for the physical projected 44-term stencil. Other public non-equivalent rank-23 algorithms and positive-dimensional families exist, for example [Courtois et al.](https://arxiv.org/abs/1108.2830) and [Heule et al.](https://fmv.jku.at/seidl/papers/heule19c.pdf); the theorem does not implicitly include them. No claim is made for optimal lookahead over the ternary/quaternary masks, or for stronger current sparse multiplication methods outside this price model.
