# F171 — quotient-three ten exterior dyads: geometry census and a full-rank length-46 obstruction

Use the fully repaired F170 (no smaller minimum exterior count anywhere), F106 (injectivity of the seven-dimensional native correction incidence), and F109 (exact Hamming distance). If a binary rank≤48 candidate in the independently gauged Strassen² neighborhood has (q,k)=(3,10), it is minimum exterior count for length≤48. Write r for the exterior coefficient rank and s for the number of omitted native terms, so 5≤r≤7 and 11≤s≤13; a candidate of length≤46 would have s=13.

**No full-coefficient-rank length≤46:** at r=7 there is no possible s=13 footprint. At r=5, F130/F141 cap s≤11, so a candidate must have length 48. A possible length≤46 in this neighborhood could occur only at the intermediate rank **r=6**, which is not excluded. These are scoped binary statements and do not give an integral rank48 formula or global lower bound.

## Corrected exact geometry and extension argument

Use the revised enumeration of F166: allow the weighted lower bound b to be anywhere from 5 through r; do not identify it with the physical rank. For each canonical local dimension profile choose every admissible local output mask from the verified 36 independent per-leaf gauge dictionaries, compute actual physical rank, prune true rank>r early, and retain every 11-slot subset spanning r. F106 says every such subset of a minimum's omissions must span r. The exact no-coloop cut applies to the actual evaluated code because it sits inside the full incidence code even when r<7. At r=7, F89 further excludes any 8-slot rectangle (at r=6 we delay the F161 full-rectangle filter to extension). Exact inner/outer actions stitch all marked footprints.

- r=6: 10,477 normalized accepted selections, **4,673 orbits /959,382 physical selections**, including b=5 and b=6.
- r=7: 660,046 normalized accepted selections, **348,788 orbits /74,513,412 physical selections**, including b=5,6,7, after no-coloop and F89. These are output footprints before quotient-code or physical exterior checks.

For s≥12, take any eleven of the omitted outputs that span r, and append an admissible selected slot in that exact physical span. Check the actual combined mask against the independently chosen gauge dictionary in the changed leaf. In the native evaluation code a distance-two word must acquire a 1 at the appended slot to produce the minimum distance three required by F109 at s=12. To reach s=13, independently append another admissible slot (enforcing the same whole local gauge dictionary) and require every remaining distance-three word to acquire 1. This is equivalent to minimum distance≥4. The F89/F161 rectangle conditions are applied on each actual extension, not on just its first leaf selection. Completion covers every s=13 footprint since its evaluations punctured at either new slot necessarily have distance≥3.

The exact replay gives the following 11-footprints that admit any distance-compatible extension; parent weights and extension incidences are not claims of decomposition or deduplicated extended footprints:

| Coefficient rank | Parents of possible length47 (12 omissions) | Parents of possible length46 (13 omissions) |
|---|---:|---:|
| 6 | 1,597 orbits /327,726 weighted | 563 orbits /108,216 weighted |
| 7 | 8,164 orbits /1,755,162 weighted | **0 / 0** |

For r=7, F106 makes the full incidence code exactly the native evaluation code on all omissions, so the distance test is directly applicable. For r=6 it is only a necessary test: the full formal incidence rank seven still needs one extra direction, which may independently lower the minimum distance. No argument quietly imagines an augmented code when the base distance fails.

A preparatory F77-based individual profile screen derives 47 local rank vectors from all 701,487 exact pair-atlas records and rules out another 140 r7 orbits /29,754 weighted as soon as the possible rank-two covariants span dimension below three. F81's rank-two clique proof bounds every class at size≤3 in any minimal configuration, independently of q; the complete ten-label code list uses this structural condition. The remaining strong low-weight/gauge filters are not yet a full exclusion.

Replay: class-seeds/arbitrary-single/strassen_nested_quota3_corrected_geometry_input.py with (mode,rank,s,bmin,bmax)=(0,6,11,5,6) and (0,7,11,5,7), corrected_geometry.cpp plus stitch audit, strassen_nested_quota10_minimum_output_distance.cpp with complete _overomit logs, and strassen_nested_quota10_full_coefficient_local_incidence.cpp. Everything remains local.
