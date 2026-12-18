# E11: The five oblique restrictions are a parametric rational theorem

Let `n=2d`, `m=d−6` and `d≥13`. The pinned square LITA identity at revision `1486ce42b393f689f509ecd79717f8bc98a9d57b` has rational rank at most

`R(n)=(n³+9n²+17n+12)/3`.

The five constructions below prove the upper bound **`R_Q(<2d−5,2d,2d>) ≤ R(2d)−39d−11`**, simultaneously for every integer `d≥13`. This does not claim optimal rank. The additional seven eliminations checked in E09–E10 are not used in this theorem.

## Why the certificate is finite and exact

Partition the real LITA vertex names into six fixed vertices (`f0…f4,L`, where `L=d−1`), and `m` ordinary vertices. Keep the synthetic LITA vertex `X` separately. The basis change in `construct.py` is equivariant under `S_m`, the permutations of ordinary names simultaneously in both colours and all three tensor roles. Our term tags are the pinned LITA triangle, cube, edge, boundary, and center terms; within cube terms assign the total scalar to factor 0, so that a cyclic change of triangle labels changes no raw form. The term tag representatives and their set of covered vertices follow the LITA source, rather than decompositions from a numerical rank scan.

The five removed coordinates in the *original* row/column coordinates are `B2,A2,B3,A3,B0`, where `A` and `B` name the two colours (`row,col,row,col,row` in the fill factor). Each set of chosen pivot forms has 12 fixed rows and two ordinary row types containing one moving name, for a total of `12+2m=2d`. One factor is directly restricted; the other is replaced using an oblique fill, exactly as in the original `construct.Scheme.cut`. The five lifts preserve matrix multiplication because the opposite factor is zero on the removed coordinate, irrespective of how the fill is chosen.

For one such fill, let `C` be the coefficient matrix of the deleted row/column of the pivot forms. Equivariance gives a fixed-fixed block `A`, fixed-to-ordinary block `T` repeated per vertex, ordinary-to-fixed block `D` repeated per vertex, and ordinary-ordinary blocks `E` when the two ordinary labels coincide and `N` otherwise. Therefore `C` acts by the blocks

`[[A,mT],[D,E+(m−1)N]]` on fixed components plus uniform ordinary components, and `E−N` on zero-sum ordinary components.

These are 14×14 and 2×2. The checker computes them in `Q(m)`, inverts and multiplies them back to identity, and tests the inverse denominators for integer poles. The only possible nonconstant denominator is `m+4`. For a target coordinate `(u,v)`, the RHS of the uniform block is the vector of fixed pivot coefficients and the averages of ordinary pivot coefficients. The 2×2 inverse acts on each ordinary pivot pair's deviation from this average. The filled coefficient is the original coefficient minus the deleted-row coefficient contracted with this solution. This is the ordinary exact oblique fill, not a dimension extrapolation. Averaging uses `1/m`, which is defined throughout the domain. The base LITA forms only have potential parameter poles at `m=-4,-5,-6`, also outside the domain.

`five_cut_symbolic.py` implements the entries, after the pinned integral basis change, directly as elements of `Q(m)`. In a vertex sum, all fixed vertices and explicitly named ordinary vertices are evaluated individually; all remaining vertices give the same coefficient and are counted with multiplicity `m−s`, where `s` is their named count. For each putatively zero factor at each cut, it enumerates all possible equalities among the two coordinate vertex names and the names of the source tag. Evaluating the resulting scalar rational function to exact zero certifies all coefficients of that factor, not only coefficients at an evaluated `m`. The list of candidates was obtained from an existing d=13 recipe, but that example is not used to infer any zero identity.

All 284 killed orbits have either no ordinary vertex or exactly one. Thus they contain exactly 245 fixed terms + 39m moving terms in total, disjointly across the cuts. Hence the final count is at most `R(2d)−245−39m = R(2d)−39d−11`. Denominator checks and intermediate cumulative counts are in `five-cut-symbolic-certificate.json`.

## Reproduction and limits

From this directory, `SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B verify_five_cut_symbolic.py` runs the certificate. Its only nonstandard dependency besides the original project is SymPy (the FLINT backend is optional). `five-cut-death-seed.json` is the candidate list; `five_cut_death_seed.py` reproduces it with the original numerical cut code. The source basis change and even LITA formulas are visible in `construct.py`, the pinned LITA script, and `five_cut_symbolic.py`.

This proves a family of upper bounds. The bounded benchmark in E09–E10 gives evidence at specific formats, not a global superiority theorem and not an exponent claim. Recipes and exact tensor checks for the extra seven eliminations at individual sizes are separate and do not enter this proof.

A separate executable cross-check `audit_symbolic_cuts_against_pinned.py` compared the symbolic calculator, in an arbitrary proportional gauge, against the independently implemented pinned square source plus original numerical cut operator: 44,882 coefficient matches at d=13 over the starting square and all five cut stages, including every term family and the exceptional 0→1 edge. Products of three gauge fractions agree with the original rational term weights. See `five-cut-pinned-crosscheck-d13.json` and the separate symbolic count of 46,628 coefficient identities in the main certificate.
