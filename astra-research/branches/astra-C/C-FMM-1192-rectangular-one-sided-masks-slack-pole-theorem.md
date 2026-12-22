# C1192 — one-sided masked rectangular tensors: a quantitative near-saturation pole gap

**Candidate generalization, not an unrestricted border-rank bound.** For M=⟨a,b,t⟩ (a,b≥2), restrict the long physical input to any h-dimensional subspace of its bt-dimensional space. Let `q=a+b−1`, `p=a−1`, `δ=binom(q−1,p)`, `g=binom(q,p)=qδ/b`, and suppose the restricted tensor admits a Laurent approximant with `r=ceil(gh/δ)=ceil(qh/b)` simple terms and error O(ε^m), m>0. Put `s=rδ−gh` (so 0≤s<δ). If

```
  a h − r > s (a−1)(b−1),
```

then the largest primitive scalar pole satisfies `P ≥ m + m/max(1,s)`. For **any** one-sided restriction of ⟨2,2,t⟩ retaining h inputs, this says `P≥2m` at the candidate `ceil(3h/2)` terms whenever h is even and h≥2, or h is odd and h≥5. Transpose for restrictions on the other long leg. The h-subspace may be an integral moving direct summand, with the target the physical tensor restricted to that subspace at each parameter; no lifting affine mask conditions are required. The exact-rank formula for the unmasked 22 case is prior Shitov, not a result here. Different from F887's full slack theorem: the cutoff is at the retained-source saturation size, and the conclusion is a pole/error ratio using sharpened minor valuations.

## Expansion at the retained-source saturation count

Extend the masked tape by zero on a chosen split complement of its long-input subspace and fill the omitted input directions with their EXACT native slices, without counting this fill as products. For a fixed safe q-dimensional short quotient, its full degree-p Koszul map differs from the native invertible full map by O(ε^m). With split term exterior factorizations, the rδ expansion satisfies `U D V = K_ext Π`, `V Π=V`, where Π has image dimension gh. Hence `V K_ext^-1 U D` is idempotent of rank gh and the complementary matrix `L=V K_ext^-1 U−D^-1` has rank s. In each diagonal δ×δ block an inverse scalar of negative valuation would dominate its integral other entries and give rank δ>s, so all P_i≥0.

Let d be the minimum width-contracted physical overlap valuation among the B_i (extended by zero on the split complement) and C_j. For d<m, replacing K_ext^-1 by native inverse in L costs O(ε^m), and the native unweighted overlap contractions all have entries O(ε^d). Any P_i<d would dominate a whole diagonal δ×δ block, again impossible. Thus P_i≥d. Both L and the native replacement have order ≥d, so their (s+1)-minors differ by O(ε^(m+s d)). After exterior sandwiching, multiplying by the Chow local coordinate, and taking its residue, the normalized scalar physical overlap matrix

```
D_(ν,u) = (ν B_i C_j u)_(i,j)
```

has all (s+1)-minors O(ε^(m+s d)). This is the simple native residue recovery in F875/F887 (one width-one inverse pole times identity on width, then pick one exterior coordinate for each label). Use generic quotients there avoiding the finitely many primitive head annihilator rulings; coefficientwise divisibility extends to the divisor. If d≥m all overlaps are already small enough.

Choose generic common short pivot and the physical frames complementary to it. In each of the finitely many scalar blocks used below, the smallest Smith exponent of D_(ν,u) is d itself: a nonzero leading physical matrix pairing with rank-one test directions does not vanish identically, and all these dense opens coexist. For s=0 the entries are O(ε^m). For s≥1, the sum of the first s+1 Smith exponents is ≥m+s d; if that exponent is finite, monotonicity and the first=d give `σ_(s+1)≥(m+(s−1)d)/s≥m/s`. The infinite-exponent case is immediate. Thus each required scalar block is a rank≤s matrix plus one of valuation at least `m/max(1,s)`. This is a local Smith decomposition, not an assertion that rank over a nonreduced ring is determined by unshifted minors.

## Moving short heads and crossed rank deficit

Use the moving-center projection from F851 for any actual short head: if its distance to rank one is d_i<m, choose a formal Chow chart containing that head with native Chow equation f of order d_i (or choose a safe good reduction when d_i=0). This uses the rank-one completion at a unit pivot and a transverse kernel through its residue, with simple normal variation. Specialist F451 gave a useful shortcut covering every mask: `f K_0^-1` is integral by the reduced native width-one determinant and width factorization. For split inclusion i of the retained source and integral left inverse p_i, `p_i(f K_0^-1) K_0 i=f I`. On the perturbed retained map the same equation is `f I+O(ε^m)`, full source rank gh if d_i<m. But the selected projection kills one term, giving `≤(r−1)δ<gh`. Thus each primitive short matrix is rank-one-complete modulo ε^m. This avoids any detailed masked Smith model on exceptional rulings.

The full crossed physical flattening is a square identity of size abt. Restrict its row space by the masked B factor and take the matching integral section in the column coordinates: native square identity of dimension ah, perturbed `F=I+O(ε^m)`. Extend each B_i by zero using precisely this same section. Correcting all short matrices to literal rank one using a common pivot produces a matrix of rank≤r, with difference `ε^(m−P) C Λ B` as in F875 §4. The integral block Λ per label is rectangular `(a−1)×(b−1)`, from its altered short entries and scalar weight. The internal product `B C`, organized by the complementary physical row and column indices, has `(a−1)(b−1)` scalar overlap blocks of the type D_(ν,u). (These are disjoint row/column block slots, each with a term-label pairing matrix. Embedding the block rank bounds in the whole rectangle uses ordinary rank subadditivity.) The projected crossed identity is what identifies this internal product with the extended B_i C_j contraction: the insertion of an extended B_i is already in the matching section, so the intermediate projection leaves it fixed. Also `B F^-1 C−B C=O(ε^m)`, hence the same separation works for `B F^-1 C` and remains true after multiplying by integral Λ.

If `P<m+m/max(1,s)`, the large-valuation internal part goes to zero after scaling `ε^(m−P)`. Thus `I−ε^(m−P) B F^-1 C Λ` differs from an invertible matrix by rank at most `s(a−1)(b−1)`. The ordinary `I−XY`/`I−YX` kernel correspondence holds also for rectangular intermediates (send x↦Yx and reverse v↦Xv). It bounds the nullity of the repaired crossed flattening by that number, contradicting its deficit ah−r. All orders allow equality; the statement is a necessary lower bound on maximal scalar blow-up, not a ban on high-pole arcs or a conversion to an exact-rank upper.

Prior audit: F451 a131c33a… independently verified C1184 §§1–3 (2×2 short rank-two B mask, h=2t−1,s=1) and suggested the elementary split-inclusion short-head proof used here. The general rectangular expansion, Smith bound, and rank count are the delta awaiting targeted audit.

## Stronger multi-minor envelope (same proof, useful at large h)

Write `c=(a−1)(b−1)` and `k=ceil((ah−r)/c)` (so the stated hypothesis is k>s). For s≥1 the same argument actually gives

```
P ≥ 2m − [(s−1)/(k−1)] (m−d)     if d<m,
P ≥ 2m                           if d≥m,
```

and hence the uniform ratio `P/m ≥ 2−(s−1)/(k−1)`. To see this, at a safe quotient the exact rank-s matrix and its native replacement agree to order m, and both have entries of order ≥d. Expand any k×k minor using columns from the exact rank-s matrix and the error: at least k−s columns must come from the error, so its order is ≥`s d+(k−s)m`. The same estimate survives Chow specialization and extraction of one row/column per label as before. With σ₁=d each scalar block obeys `d+(k−1) σ_k ≥ Σ_(i≤k)σ_i ≥ s d+(k−s)m` (trivial when σ_k=∞). If k exceeds label count the Smith exponent is by convention ∞. In the only contradiction regime, the proposed bound for P implies P−m<m; below-order-m Smith exponents are unchanged by an O(ε^m) perturbation, or equivalently split off the first k−1 Smith directions and keep the remaining high-valuation block. Were P strictly smaller than the displayed bound, each physical block would contribute at most k−1 low directions after scaling. Their total rank at most c(k−1) falls short of ah−r. The s=0 case retains P≥2m. At fixed short a,b and increasing retained dimension h, this two-sided-in-the-error-exponent envelope tends to 2m from below, even without s=1.
