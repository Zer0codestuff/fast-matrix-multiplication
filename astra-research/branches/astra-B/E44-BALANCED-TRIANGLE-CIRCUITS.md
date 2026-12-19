# E44 balanced triangle circuits: hypercube on the odd LITA local factors

This is arithmetic at fixed product rank. Use the same E38/E43 exact products and E40/E41 pair corrections where present. Q throughout. Unit cost for binary addition/subtraction or multiplication by a nonunit constant; signs, fanout and copies are free. Counts are straight-line scalar operation upper bounds, not wall-clock performance.

## Local symbolic lemma

On a directed triangle, an odd-LITA active leg has eight normal forms, two unbarred/barred cubes and six triangular mixed factors. They use exactly one color from each of three directed arcs, with coefficients ±1. The ordinary Steiner circuit costs at most 15 triangle-local additions, with all one-arc sums/differences cached across triangles. Mark an arc whenever its color quartet satisfies `(x,−x,y,−y)`. There are eight distinct formal normalized targets after quotienting these signs. Join two targets if, after a global choice of sign, they agree on two arcs (and so differ by one cached single-arc difference). If b=1,2,3 arcs are marked, the graph has respectively 4 components of 2 targets, 2 of 4, or one of 8. In fact they are disjoint b-dimensional cubes. One initial two-arc sum and one final add create the first target of each component; every further target needs one addition applied to its parent plus the cached difference. Consequently the three local costs are **12,10,9**. This only uses a finite symbol table, not a rank or numerical fit. If one or two of the eight Q3 targets are not needed, the remaining graph stays connected and costs **8 or 7**, respectively.

Exact check: `balanced_triangle_palette.py` generates the formal targets from the raw cyclic rule. For all 21 leg/mark cases, it validates their exact signed transitions, the component counts, and the 12/10/9 gate counts. Additional single/two-target deletion cases replay the fixed E38 and E41 pivot positions. `compile_E35_odd_steiner.py` reconstructs each target from its chosen parent and the shared arc difference; pairs are cached by indices. The compiler checks all relevant linear factor coefficients versus the old staged circuit, not just ranks or sampled arithmetic.

## Application to E43

Retain the E43 cut sets `S₁⊆S₀` (sizes ℓ,k), or take no second cut (ℓ=0). C incoming columns whose vertex is in S₀ have exactly the above signed colors, by the E38 shear. This holds for every real source vertex; a directed real triangle has one arc entering each of its distinct vertices. The projected A phase has the same column balance on S₁ from the other-axis shear; the upper-only physical A ghost (including its two-product π choices) leaves these opposite-color sums unchanged. For A we apply the new forest to triangles *not wholly in S₀*, so we do not claim the same gate saving twice on cubes already rewritten by the E38 A substitutions. Inside S₀ the former A structured patch still costs at most 11 per orientation; B's E41 structured patch in S₁ costs 10. C can discard the A pivot on each orientation entirely in S₀ and the B pivot on each orientation entirely in S₁. In the emitted DAG the discarded targets are available for coefficientwise proof but excluded from the live forest and evaluation.

Let `t_b(s)=2 C(s,b) C(d−s,3−b)` and `a_b(k,ℓ)=2 C(ℓ,b)[C(d−ℓ,3−b)−C(k−ℓ,3−b)]`, for b=1,2,3. Write `γ=(3,5,6)` for the achieved local savings by b. Then

```
S_C = sum_b γ_b t_b(k) + 2 C(k,3) + 2 C(ℓ,3)
S_A = sum_b γ_b a_b(k,ℓ)
linear ≤ r + 90 C(d,3) − 8 C(k,3) − 10 C(ℓ,3) − S_C − S_A + O(d²).
```

Indeed the original 15 local gates × 3 legs × 2 orientations yield the 90; remaining input rebases, edge signals, synthetic triples, and compressed A/B physical completions are quadratic. Transposing the output linear map adds the standard `r−#outputs` term (the negative square-size term is absorbed in O(d²)), with signed arc differences and root pairs taking the same leading count. If ℓ=k=d−4 as d grows, `r=2d³+O(d²)` and the coefficient bound is `(17/3)r+O(d²)` on this construction. This is not a claim that the resulting highly rectangular family beats classical arithmetic or any global frontier. It only compares circuits for this explicit rank decomposition.

## Reproduction and checked costs

Use the E43 commands with `--balanced-C`; append `--balanced-A` on the double-cut compiler. Plain E43 and balanced E44 use identical product factors up to the exact coefficient replay (the output adjoint implements the same linear map). Do not use archive mode to overwrite a previously pinned E43 witness; no new Brent certificate is needed for an identical tensor decomposition.

| Geometry | Products | E43 linear gates | E44 linear gates | Exact local factor comparisons |
| --- | ---: | ---: | ---: | ---: |
| 17×18×21 | 3,873 | 34,454 | 33,916 | 4,149 C + 2,016 A (base and ghost) |
| 29×29×33 | 14,086 | 114,497 | 113,464 | 14,606 C |
| 29×32×33 | 14,403 | 116,640 | 115,544 | 14,405 C |
| 20×32×33 | 12,813 | 104,940 | 102,662 | 13,253 C |

Each tested full compiler also validates dense Q input-output trials after applying the selected gate plan. The first uses both A and C optimizations, the latter three rows as recorded here only C. The original E43 expanded Brent verification and archive digest remain the provenance for all matched factors. All research and outputs are local.
