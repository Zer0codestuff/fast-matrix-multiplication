# F71 — exact native output capacity and minimal quotient-two footprints

No new rank48 decomposition. F70 excludes binary quotient 0 or 1 for every nested Strassen-squared center. The results below give additional exact necessary conditions (not exclusions at quotients ≥2 in general).

Let `c_i⊗d_ij` be the 49 native third-factor directions of an independently inner-isotoped nested layout, for any of the three choices of output mode. For the seven native directions in a single 4-dimensional Strassen frame the largest number in a subspace of dimension 0,1,2,3,4 is `f=[0,1,3,5,7]`. A common flag realizing all five values is directly verified. All three native configurations consist of three binary lines through a single central point, with the three directions independent modulo that point.

## Exact capacity

For selected native directions in leaf i let `E_i=span(d_ij:selected)` of dimension `e_i`. Put `S_t={i:e_i≥t}`. The dimension of the combined output span is at least

`Σ_{t=1}^4 rank{c_i:i∈S_t}`.

Indeed, for each independent outer set I the sum of the spaces `c_i⊗E_i` over i∈I is direct, so the dimension is at least `Σ_{i∈I}e_i`. The maximum weighted independent-set value is the displayed sum, by the ordinary greedy matroid theorem (take an independent maximum-size set inside each threshold set, nesting the selections). There are at most `Σ_i f(e_i)` selected directions. This upper bound is sharp as a maximum over the nested family at each requested span dimension: use matching inner copies and E_i from the common flag with dimensions e_i. Then the dimension is exactly the displayed sum, since the four flag coordinates separate, and each occupies f(e_i) native directions. No assumption of independently rotating arbitrary inner GL4 bases is necessary for the attaining examples; identical copies suffice.

Enumerating all 5^7 choices of e_i against the exact outer rank function gives the maximum below, uniform across all three output modes:

| span dimension d | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| max native directions | 0 | 1 | 3 | 5 | 9 | 11 | 15 | 17 | 21 | 25 | 27 | 31 | 35 | 37 | 41 | 45 | 49 |

## Consequences for a prospective binary rank48 decomposition

Suppose it has k exterior pair dyads, whose images modulo the corresponding native pair space span dimension q. The ambient identity lies in the native pair space, so the tuple of exterior coefficient vectors satisfies q independent linear relations. Their span H has dimension ≤k−q. Every genuinely omitted native dyad has its fixed output coefficient in H. At least k+1 native dyads must be omitted, since at most 48−k inside dyads are utilized. Thus `k+1 ≤ capacity(k−q)`. In particular the first possible k for q=2,3,4,5,6 is respectively **6,7,8,10,12**; F70 strengthens the q=1 case to complete impossibility. These are lower bounds on exterior counts, not existence.

For q=2 and k=6, the omissions span H in dimension exactly four (dimension three can house only five native points). Up to sorting, the dimensions e_i of the affected leaves can only have the positive profiles

- `(4)`, `(3,1,1)`, `(2,2,1)`, `(2,1,1,1,1)`, `(1,1,1,1,1,1,1)` (capacity seven);
- `(2,2,2)` (capacity nine).

The `(4)` profile is impossible: each of the seven native outer dyads admits a **decomposable** outer pair functional selecting that dyad alone, as checked by exact evaluation on the 225 pairs of nonzero linear forms. Restrict on its two outer factors to such a selector. All other retained native terms disappear; at most 7−n_i old terms in the selected leaf and k exterior rank-one terms survive. With n_i≥k+1 this would compute inner 2×2 multiplication in at most six products, impossible. This argument excludes any single-leaf omission pattern in any quotient, not just q=2.

For `(2,2,2)`, the three affected outer directions must be the three points in a plane. In a basis with third point `c₁+c₂`, the dimension of `c₁⊗E₁+c₂⊗E₂+(c₁+c₂)⊗E₃` is `Σ dim E_i−dim(E₁∩E₂∩E₃)`. Since this is at most 4 and each dimension is 2, all three E_i coincide in a single inner plane. Thus H is exactly a 2×2 tensor product subspace. This rectangular profile is the only one permitting eight or nine omissions at q=2, k=6. The four remaining capacity-seven patterns, as well as this rectangular pattern, are not yet excluded.

Replay in `class-seeds/arbitrary-single`: `python3 -B strassen_nested_output_capacity.py`; JSON includes witnesses and all threshold ranks for the low profiles. All field and quotient distinctions here are F₂ statements about native layouts and candidate reductions, not about arbitrary Q algorithms.
