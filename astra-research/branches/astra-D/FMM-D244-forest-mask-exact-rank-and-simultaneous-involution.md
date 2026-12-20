# Forest-masked matrix multiplication has exact rank; application to binary symmetry

Let G be a bipartite graph on physical matrix rows and columns. Keep only the output cells corresponding to its edges in the product with shared inner dimension k. Over **any field**, every leaf edge `e` contributes exactly k to the tensor rank:
    R(T_G) = k + R(T_{G−e}).
In particular, for a forest R(T_G)=k|E(G)| regardless of shared inputs.

Proof. Suppose e=(i,j) is the only edge on its row i, and split the A-factor coefficient space as L⊕A', with L the k coordinates of that row. The T_G flattening on L has k independent slices e_{j,c}⊗w_{ij}, c=1,…,k. In any decomposition, the first factors projected on L therefore span L. Choose k product slots whose first factors project to a basis of L. Their full first factors span a complement to A'. Project the first factor along that complement onto A', killing those k products. On the output factor also kill w_{ij}. This second projection kills all modifications to other A slices arising from the projected L terms. The remaining tensor is exactly T_{G−e}, proving the lower; independently computing the leaf's dot product gives the upper. A column leaf is identical after interchanging input factors. Inductively one can also strip leaves from any graph before bounding or decomposing its remaining core.

## Symmetric binary application

Let s be a physical involution, trivial on the inner dimension and nontrivial on both outer axes, with t_R moved row pairs and f_R fixed rows, and t_C moved column pairs and f_C fixed columns. A decomposition invariant under s partitions into singletons and exchanged pairs.

Restrict both inputs to s-invariant matrices (the values in each moved pair of rows/columns are equal). Extract one ordinary output entry for each pair of compressed row/column labels. This is classical multiplication with compressed dimensions (t_R+f_R,2,t_C+f_C). An invariant rank-one singleton vanishes whenever any input is a moved repeated pair; hence it is supported only in the entirely fixed rectangle. Every exchanged pair instead gives **at most one** bilinear product after restriction because both input factors agree on the two slots. On projecting the output to the complement of the fixed rectangle, the required rank is that of the corresponding cross-shaped graph, and only paired orbits contribute. Separately, restrict both inputs and the output to strictly fixed physical rows/columns. This restriction kills every exchanged pair because both input factors and output forms agree there; only singleton orbits contribute. Therefore
  number of terms ≥ 2 R(T_cross) + R(⟨f_R,2,f_C⟩),
with no overlap between counted orbit cohorts.

If s has one moved row-pair and two fixed rows and one moved column-pair and three fixed columns, T_cross has graph formed by one central edge, two leaf rows and three leaf columns. It is a tree with 6 edges, so rank exactly 12. The strictly fixed (2,2,3) rank is at least 11 (Shitov/Yang). Therefore **every such symmetric binary algorithm has at least 35 products**. This rules out the two remaining order-four classes with left Jordan partition (3,1), inner partition (2), and right partition (3,2) or (3,1,1): their square has precisely this involution type. The D240/D241/D242/D244 joint class list therefore leaves 7 mixed candidates and 6 pure candidates, not an unrestricted rank bound.

For the type with one moved row-pair/two fixed rows and two moved column-pairs/one fixed column, stripping the single leaf column reduces T_cross to ⟨3,2,2⟩, so the pair count is at least 13 and the singleton count is at least 4. Total≥30 in this last nonpure-only class; not sufficient to rule it out.

Primary small-shape input: https://arxiv.org/html/2609.14393v3. No external publication, no priority claim for the forest lemma as an abstract substitution fact.
