# C956 — Forest normal form for optimal width-two tapes with minimum pair-bank ranks

**Exact local classification, all fields.** In C952's private width-two matching model with k sites and k+1 private gates, the following are equivalent:
1. Every separately viewed ordered physical crossing has the smallest possible output-flattening rank, two.
2. Every crossing contributes only to its two incident output sites (strict anchoring).
3. After local paired basis changes and gate gauges, the tape is a rooted-forest difference construction: one gate at an artificial root and one at every site; the output at site i is a nonzero scalar multiple of its parent gate minus its own; a pivot at j switches to lane 1 exactly the sites on the forest path to j.

This does not classify width three, excess greater than one, or arbitrary entangled corrections across physical pairs. It shows that improving a **minimum-rank per-pair** width-two tape cannot create nonanchored residuals by choosing a more general factorization.

## 1. Minimum rank forces laminar binary lane supports

Use the C952 normal form. All kernel coordinates (x_j
e0); absorb (x_j^{-1}) into the j-th gate's right factor and (x_j) into its output column. The routed gate operator now has (ker W'=langle{f1}angle), and
[
  W'(b_i)=-e_i/t_i,qquad
  D'_{ij}= egin{cases}t_iE_{00},&b_{ij}=0,\-t_iE_{11},&b_{ij}=1,end{cases}
]
with (t_i
e0). The nonpivot (j_0) has all (b_{ij_0}=0). Write (I_i={j:b_{ij}=1}) on the k pivots, a nonempty family with linearly independent indicators. Let (u_{ij}
e0) denote the left scalar on the specified local lane; the right scalar is ((-1)^{b_{ij}}t_i/u_{ij}).

For distinct sites i,h the physical crossing evaluation span before W' has dimension equal to the number of occurring binary pairs of lane labels, by disjoint supports. Rank two after W' therefore forces exactly three occurring patterns (C952 gives at least three, and losing the one-dimensional kernel cannot reduce four to two). Having 00 always, exactly three also means the two sets (I_i,I_h) are disjoint or strictly nested, since both indicators are independent. Thus all (I_i) form a laminar forest under inclusion. Moreover the crossing span must contain ({f1}), which for disjoint supports means its coefficient vector on each joint-pattern class is a nonzero constant on that class. In the normalized local factors this is equivalent to (u_{ij}/u_{hj}) constant on each of the three classes.

Under this constancy, the crossing span is exactly (operatorname{span}({f1},b_i,b_h)): all three vectors belong to the three-dimensional space of functions of the three pattern classes, and they are independent. Applying W' yields precisely the two incident output directions. This proves implication 1→2. Conversely strict anchoring gives rank at most two on the pair, hence exactly two by C952.

## 2. A laminar family of k independent sets on k pivots is a forest of subtrees

Every set (I_i) contains a pivot index not covered by its maximal proper included sets; otherwise its indicator is the sum of those disjoint children's indicators, violating independence (including the case of no children and an empty set). These exclusive regions are disjoint across the laminar family. Since there are k pivots and k sets, every region is a singleton, and the regions partition all pivots. Label the exclusive pivot of (I_i) by i. Thus (I_i) is exactly the pivot set of descendants of i (including i), and (b_{ij}=1) if and only if i is an ancestor of j. Add the common artificial root (j_0), parent of every top-level set.

The standard pivot basis vector at site j equals (b_j-sum_{h	ext{ child of }j} b_h), while ({f1}-sum_{j	ext{ root}}b_j) is the basis vector at (j_0). Applying W' therefore says precisely that output i is ((P_{mathrm{parent}(i)}-P_i)/t_i).

## 3. Gauge turns a forest edge into an actual one-site update

For a fixed parent-child pair of **gates** ((mathrm{parent}(i),i)), their (b)-patterns differ only at physical site i. For any two physical sites (h,ell
e i), the two gate indices therefore lie in the same pair-pattern class at ((h,ell)); the rank-two constancy gives
[
 rac{u_{h,i}}{u_{ell,i}}=
 rac{u_{h,mathrm{parent}(i)}}{u_{ell,mathrm{parent}(i)}}.
]
Thus the common relative scaling (u_{h,i}/u_{h,mathrm{parent}(i)}) is independent of h outside site i. If there is only one such site the assertion is automatic; if none, any scale works. Recursively from the artificial root, gauge each child's left factor by the inverse of this ratio and its right factor by the reciprocal gauge. This is possible on an actual tree with no consistency cycles, preserves products, and makes both factors literally agree with the parent at every other site. Each physical site's factor only changes on the edge that introduces that site, so its scalar depends only on whether its lane is switched, not on the descendant pivot. This proves 1→3. Finally in a forest difference tape, the two gates of output i agree off site i and their physical diagonal difference is (t_iI_2). Hence corrections involve only row or column i, giving 3→2.

Explicit normal form, with (a_{h0},a_{h1}
e0):
[
P_j=left(sum_h a_{h,b_{hj}}A_{h,b_{hj}}ight)
     left(sum_h(-1)^{b_{hj}}t_h/a_{h,b_{hj}}, B_{h,b_{hj}}ight).
]
The root has all lane bits zero. Choosing (a=t=1) gives a signed integer identity over arbitrary associative unital rings also, with no change in factor order. The known single shared-sum tape is the forest of isolated sites below the common root; arbitrary nested supports give a family of different tapes but do not evade the strict-anchoring barrier.

The uniqueness asserted is only of this structural encoding after choosing the C952 normal-form pivot and local paired bases; it is not uniqueness of pivot choices, gauges, or forest under arbitrary reparameterizations of the tensor.
