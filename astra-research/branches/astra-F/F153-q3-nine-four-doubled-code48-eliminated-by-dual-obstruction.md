# F153 — q3,k9 full-rank code48 is completely closed

Code48 has four doubled labels and one singleton. The three doubled labels `1,2,3` form a Fano line; the two doubled labels `1,4` also sum to the singleton `5`. The exact repeated-Fano-line obstruction of F152 applies to code48 **without reference to any of the other three exterior slots**: the tested necessary template uses only the six literal exterior endpoints in the three doubled line classes, together with the same rank-six correction incidence and common native gauges. Any factor collision across those endpoints still creates a triple by the same flip (or lowers exterior count), neither possible in the surviving model. The same template solver is therefore a valid negative certificate on every code48 footprint where it completes. The other required center is already checked by the separate exact singleton-center broad solver, and F128 handles the remaining explicit center/line joins.

Complete final code48 census: **5,679** geometry/code cells after the earlier low-word and geometry filters, weighted **1,153,575**. With exact paired-mode exchange as needed, the disjoint coverage is:

| Necessary condition that fails | orbit cells | physical weighted cases |
|---|---:|---:|
| repeated doubled line | 4,474 | 912,951 |
| singleton center, among the remainder | 1,090 | 216,648 |
| complete literal join, among the remainder | 115 | 23,976 |
| unresolved | 0 | 0 |

Only code52 then remains among the four-doubled-label occupancies; other surviving q3 full-rank cases are 50,51,53. All conclusions binary and in this full-coefficient-rank neighborhood; no integral rank48 result, and not a full q3,k9 exclusion.

Replay in `class-seeds/arbitrary-single`: `...quota3_nine_d6_global_progress.py` and `...quota3_nine_d6_all_code48_verify.py`. The added ledger transfer applies the existing necessary `line` test to code48 as well as code49; no new solver status is inferred from absence of output.
