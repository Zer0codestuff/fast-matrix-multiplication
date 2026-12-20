# Uniform derivative–Koszul lower in generic common-kernel charts of ⟨n,2,m⟩

Work over characteristic zero, n≤m. This is a **conditional** exact-rank result: the generic first-column quotient family has a nonzero common right-kernel vector, with geometric nonsingularity of the physical chart (the generic argument in F500/F502 works for every n,m). Assume the first-column evaluation pencil in each used scalar slot is not identically zero; a zero term is removed before the analysis. Let r=R−nm and b=m−n. Then

    r ≥ max { n(n+1)/2,
              ceil( ((2n−1)m + (n−1)n(n−2)/3 − b(b−1)/2) / n ) }.

The quadratic term may be replaced by a sharper bound on linear syzygies in a specific chart. No field or method comparison is being claimed beyond the indicated scope.

**Proof.** F500 in arbitrary n gives an injection of the full weighted quadratic evaluation `Q=Sym²D` into P⊂ker W of dimension n(n+1)/2 and an injective physical ν:D→U, regardless of whether P or ker W is larger than Q. For a generic a∈D, split D=ka⊕V. J=f_a(U) has dimension m and contains aD⊂Q, so `E=(J∩Q)/aD` is a space of quadrics on V of dimension c≤b. Restrict every skew input to ν(V). Its skew image in `V⊗(P/J)` is the projection of the kernel of multiplication `V⊗Sym²V→Sym³V`, which has dimension `(n−1)n(n−2)/3`. The lost dimension is the space of linear syzygies of E. Pick a homogeneous quadratic monomial order, then choose a row-echelon basis p_i of E with distinct leading monomials. Each degree-3 product `x_j p_i` has the corresponding product leading monomial. The product sets for two distinct degree-2 monomials have at most one common element: such an element must be their least common multiple of degree exactly3. Hence the number of distinct leading products is at least `(n−1)c−binom(c,2)` by the two-term inclusion/exclusion inequality. A product with each distinct leading monomial is independent, so the syzygy loss is at most `binom(c,2)≤binom(b,2)`. This is also valid when the elementary lower on the number of distinct leading products is negative.

The Yang comparison has source physical part dimension `(n−1)m` and target dimension `(dim P−m)+(n−1)(r−m)`. Therefore `H≤dim P−m+(n−1)(r−2m)≤nr−(2n−1)m`. Combining with the lower proves the formula.

Examples (conditional on a generic common kernel only): `(n,m)=(6,8)` gives R≥70, `(6,9)` R≥77, `(7,10)` R≥99, `(7,11)` R≥107. At rank69 in the first case this is exactly F506. Without the common-kernel premise these numbers are **not** lower bounds and must not be used as closure prices or records.
