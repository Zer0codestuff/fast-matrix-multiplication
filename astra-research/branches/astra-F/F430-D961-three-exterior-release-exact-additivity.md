# Exact binary additivity for every release of at most three F429 exteriors

Let R₂ be the D961 core of exact ordinary F₂ rank 17, and let (E₁,…,E₃₂) be the actual unit-slope exceptional exterior dyads in the F429 49-product integer layout, reduced modulo two. For every set J⊂{1,…,32} of size k≤3,
[
 operatorname{R}_{mathbf F_2}left(R_2+sum_{jin J}E_jight)=17+k .
]
Thus any hypothetical 48-product exact binary or integer formula retaining whole atoms of that marked 32-exterior tuple must release **at least four**. This only excludes local recompression that leaves the other exterior atoms fixed; it does not obstruct the unrestricted known binary 47 or prove integer rank49 for dense M₄. It also does not enforce the same conclusion for even-trace or perturbed exteriors.

## Sequential rank charge

Use actual marginal spaces A₀,B₀,C₀ of R₂, all dimension eight and exact by the F428 lift. Let P be a released packet. Fix a permutation A,B,C of the modes in which the C factors of P span a subspace disjoint from C₀. There is a retraction f_C onto C₀ annihilating all those factors.

Let q_A be the rank of the A marginal of the tensor obtained by applying the quotient A→A/A₀ to P (computed from the actual tensor flattening, not just from the span of exterior A factors). From any decomposition of R₂+P choose q_A coefficient slots whose projected A factors are independent. There is a retraction f_A onto A₀ killing those slots, since their span intersects A₀ trivially. Apply it, losing at least q_A products. The resulting target is R₂+f_A P. Let q_B(f_A) be the B marginal rank of its quotient by B₀. From any remaining decomposition choose q_B(f_A) slots with independent B projections, and apply an analogous retraction f_B killing them. Applying f_C now exactly recovers R₂ while preserving the previous deletions. The starting rank is consequently at least 17+q_A+min_fA q_B(f_A). This uses only ordinary tensor elimination, no degeneration or rank invariance across fields.

The replay uses two easy algebraic lower bounds on q_B:
* If the C factors are linearly independent, write I for the set of indices j with f_A(e_{A,j})≠0. The tensors f_A(e_{A,j})⊗e_{C,j} for j∈I are independent, so q_B is exactly the rank of the quotient B factors on I. A required condition on I is that the original A factors in its complement span a space disjoint from A₀ (otherwise they cannot all be killed by a retraction fixing A₀). Enumerate these possible I and take the minimum.
* If the quotient-B/C dyads are independent and the span of all packet A factors intersects A₀ nontrivially, at least one A factor must survive any retraction fixing A₀. The quotient B tensor is then nonzero and q_B≥1. For orders no stronger than this bound, no search for a realizing retraction is needed.

When q_A=k, no second charge is necessary. For each J we try all mode orders with the C-disjoint condition and take the largest certified charge. The upper 17+k is the witness from F429/F428 plus the released k terms.

## Exact census and boundary

| Released k | Packets | Certified charge ≥k |
|---:|---:|---:|
| 1 | 32 | 32 |
| 2 | 496 | 496 |
| 3 | 4,960 | 4,960 |
| 4 | 35,960 | 32,720 |

For k=4 the rule gives charge 3 for 72 packets and no positive charge in this particular two-step proof for 3,168; these are **unresolved by this test**, not claims of reducibility. Every original exterior factor is individually outside the core in every mode; that alone would not prove the multi-atom census. The exact qualification that q_A is a marginal rank rather than simply a factor-count is important.

Replay from this branch: `python3 f430-replay/scout_F430_sequential_exterior_charges.py` using the pinned full F429/F428 factors, entirely integer-bit computations. The complete k≤3 result is not dependent on the later stochastic flip search.
