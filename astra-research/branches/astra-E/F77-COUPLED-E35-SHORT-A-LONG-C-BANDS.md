# Compatible E35 short-A and long-C masks with overlap-dependent counts

Use the native strong E35 two-defect leaf `(2d,2d,2d+1)`, d≥5. Mask a k×w rectangular strip of A (short×short) and a v-wide strip on one long row of C (long×short). Let E and F denote the masked A rows and the masked C columns on the same short axis; `|E|=k`, `|F|=v`, `|E∩F|=r`. Assume `1≤k≤d−4`, `k≤w`; v≥1, coordinate feasibility `k+v−r≤2d` is automatic. This is a masked identity; its whole matrix multiplication rank is not claimed smaller.

## Exact compatibility

F66 provides the k independent A row rays `u_h=e_d−e_(d+h)` for distinct star labels h≥3, h<L=d−1. B's independent strong C cohort provides a unimodular basis `{α_i,β_i}` of the common short dual axis; each selected ray in the designated C row deletes d products. Its pairings with `u_h` are zero except `β_h(u_h)=1` and `β_h(u_{h'})=0` for h'≠h. Thus choose r of the `β_h` for the overlapped physical coordinates, and v−r rays from the 2d−k available basis rays annihilating the entire A row span. Evaluation of the selected v covectors on the k row directions has exactly the required rank r.

Choose the shared coordinate basis columns corresponding to A rows to be the selected `u_h`, with prescribed β-matched directions in the r shared positions. For each of the remaining masked C columns choose a vector dual to its selected covector and zero on the other selected covectors. Complete the other coordinates by a basis of the annihilator of all selected covectors, extending the unmatched A row directions already included. The total vectors are a basis: their images under the v covectors are the standard v basis, and the remaining 2d−v vectors span the common kernel. Independent axis changes on the other two axes put the chosen A column span in its w masked columns and put the native long C row X on the designated masked long row. All three coordinate changes preserve the exact trace identity before masking.

## Exact overlap accounting

The only overlapping **counted** tag family is `column(h,j), slot4` when the selected C cohort is β_h. For `w≤d−1`, the A star counted w−1 of these terms at each h; for w≥d it counted all d. Therefore the following guaranteed savings are additive with precisely those overlaps subtracted:

| A strip width | simultaneous saving versus `R₂(d)` |
|---|---:|
| `k≤w<d−1` | `k(3w−1)+d v−r(w−1)` |
| `w=d−1` | `k(3w−1)+d v−r(w−1)+(k−r)` |
| `w≥d` | `k(3d+1)+d v−r d`, plus 1 if `w≥d+1` and h=3 is chosen |

In the middle row the F75 border pair merges one term per star not selected on C. Both border terms already disappear when β_h is selected, so no additional merge is claimed on overlapped stars. On all other stars the two retained factors stay proportional after any compatible basis changes and after applying the C mask (which can only annihilate more terms). Slot-type and coordinate labels show all other listed losses are disjoint, and the optional exceptional A triangle does not coincide with a C column cohort. This result uses the E35 pinned source, F66 symbolic coefficient support, F75 exact border relation, and B's independently established strong C theorem. It does not claim optimality of the simultaneous masking or priority of ordinary dual-space pairing.

Examples at d=8, k=2, w=7, v=8: disjoint E,F gives `R₂(d)−106=2279`; overlap r=1 gives `R₂(d)−99=2286`. Exact physical witnesses are maintained separately when verified.
