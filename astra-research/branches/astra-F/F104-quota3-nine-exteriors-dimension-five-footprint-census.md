# F104 — exact ten-slot dimension-five footprints at quotient three, nine exterior dyads

At q=3,k=9 at least ten native outputs are omitted. If their span has dimension five, select ten still spanning five. The only possible positive local marginal-dimension profiles are (3,2,2), (2,2,2,1) and (2,2,2,1,1). This follows by the same weighted outer matroid capacity bound as F71/F85, now requiring at least ten slots and threshold dimension five. The exact enumeration under the complete 36-gauge output dictionaries and verified inner/outer actions gives 12,960 ten-slot selections in 69 orbit representatives. Among these:

| Positive marginal dimensions | Largest rectangle intersection | Footprints |
|---|---:|---:|
| (3,2,2) | 7 | 2,592 |
| (3,2,2) | 8 | 3,564 |
| (3,2,2) | 9 | 648 |
| (2,2,2,1) | 9 | 3,240 |
| (2,2,2,1,1) | 8 | 2,916 |

A rectangle here always means three collinear outer directions times a common binary inner plane, with its nine canonical slots. The exact count checks all such rectangles against each footprint; it does not depend on a particular inner gauge assignment beyond admissibility of the selected output sets.

Consequently, when the exterior coefficient rank is six (full), F89 excludes every footprint with intersection eight or nine, leaving **only 2,592** possible ten-slot selections in the dimension-five omitted-output case. If the exterior coefficient rank is five, F103 eliminates every full rectangle, leaving **9,072** possible selections. The (2,2,2,1) profile is closed regardless of coefficient rank. The dimension-six omitted-output case is not addressed by these counts. There is no global q3,k9 exclusion or lifting claim.

Replay in class-seeds/arbitrary-single: strassen_nested_quota3_nine_d5_geometry.py gives the exact output-set orbits, with threshold weights, dependent-leaf intersection rules and maximum native rectangle intersection. The JSON ledger records every orbit representative and weight.
