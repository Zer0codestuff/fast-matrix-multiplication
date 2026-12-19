# Simultaneous strong E35 A/B/C masks, two-defect source

Combine the paired short-A / long-C bands of F77 with the earlier native-B opposite-leg cohort in B's E35 strong-column note. Use native dimensions `(2d,2d,2d+1)`, d≥5. A has a k×w zero strip with k≤w≤d−1 and k≤d−4. C has v zero columns in a single long row. On their shared short axis exactly r of those C columns coincide with the A masked row indices. B has one zero column on the same long coordinate as C's masked row, on u short rows disjoint from the A masked columns of the middle short axis. Thus `u+w≤2d` and the physical masks specify no unrelated zero entries.

The F77 shared-axis basis on the first short axis is unchanged. On the second short axis the F66 column covectors are supported on selected **lower** coordinates; B's d independent source row directions live entirely in the **upper** coordinates. Consequently the selected B row vectors pair to zero with every chosen A column covector. They can simultaneously be sent to the prescribed disjoint slot sets, e.g. by a common coordinate permutation (unused masked positions may be filled by any remaining basis values). On the long axis the native C coefficient row vector is `e_X`; the native B covector is `g=e_0+e_L+e_X`. Their pairing is 1, so for the shared masked slot choose basis column `e_X`, and for every other column choose a basis of `ker g`. Then both bands align at that long slot.

The B cohort consists of edge(i,0) slots8/11, i>0, vertex(0) slots0/5, and boundary(0) slot26. These tags are disjoint from F66's counted A stars, F75's two border terms per selected star, and B's strong C column-defect tags. B's cohort deletes `2 min(u,d)+[u≥d]`. Therefore the three-mask rational upper bound is

`R₂(d) − S_AC(d,k,w,v,r) − 2 min(u,d) − [u≥d]`,

with `S_AC` as in F77 (for `w=d−1` its extra k−r border mergers remain valid). No statement here concerns unrestricted matrix multiplication rank or arbitrary overlapping middle-axis masks. If the middle coordinate masks overlap, the same native source subspaces usually cannot simultaneously realize both exactly sized masks. By constraining distinct slots on that axis this theorem avoids that incompatibility, and the long coincidence is essential for the rank-one coupling used here.

For d=8,k=2,w=7,v=8,u=8, the predicted exact projected constructions use **2,262** products for r=0 and **2,269** for r=1, compared with 2,385 for the unmasked source. Explicit local verification is separate.
