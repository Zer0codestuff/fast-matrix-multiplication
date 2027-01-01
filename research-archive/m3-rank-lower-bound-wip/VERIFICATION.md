# Verification scope and provenance

The **1 January 2027 incremental update** adds checked local source snapshots to the earlier 30 December archive. Neither snapshot has been replayed as one unified project. Files are exact source copies whose local source and kernel-produced object hashes were matched against the frozen receipts; the public copies contain source and normalized checksums, not objects or private build logs. All explicit transitive checks in these receipts were standard-only: subsets of [propext, Classical.choice, Quot.sound]. This is not a full new transitive declaration audit of the aggregate here.

| Dated component | Exact checked source files | Scope |
|---|---:|---|
| [`776-abstract-foundations`](lean/2027-01-01-incremental/776-abstract-foundations/CHECKED-MODULES.json) | 1 | Local physical or abstract foundation only, not a complete residual theorem. |
| [`776-physical-foundations`](lean/2027-01-01-incremental/776-physical-foundations/CHECKED-MODULES.json) | 8 | Local physical or abstract foundation only, not a complete residual theorem. |
| [`aligned966-foundations`](lean/2027-01-01-incremental/aligned966-foundations/CHECKED-MODULES.json) | 3 | Local physical or abstract foundation only, not a complete residual theorem. |
| [`conductor-saturation`](lean/2027-01-01-incremental/conductor-saturation/CHECKED-MODULES.json) | 172 | Verified native conductor shell, including local normalized second-conductor exclusions and dimension/saturation lemmas; exact stated premises remain, not a global atom-forcing theorem. |
| [`finite-graph-and-certificates`](lean/2027-01-01-incremental/finite-graph-and-certificates/CHECKED-MODULES.json) | 802 | Physical finite graph census and conditional transfer, exact old50/55 rank and sparse certificates, zero and mixed literal closures. Physical R09/all-off-diagonal and final 333 dispatch remain uncompiled. |
| [`global-integration-partial`](lean/2027-01-01-incremental/global-integration-partial/CHECKED-MODULES.json) | 486 | Incremental global-integration foundations and conditional public AB interface. Explicit unresolved forcing and graph-terminal premises remain; no unconditional public theorem. |
| [`large-gale-partial`](lean/2027-01-01-incremental/large-gale-partial/CHECKED-MODULES.json) | 26 | Verified large-Gale [14,11,7] group/capacity foundations; no complete exclusion. |
| [`low222-single-saturation`](lean/2027-01-01-incremental/low222-single-saturation/CHECKED-MODULES.json) | 21 | Verified exact physical local residual modules for keys [11,11,3], [15,11,1], [7,6,6], [15,6,6], [11,7,6], [11,6,6], under stated literal graph and minimality premises. |
| [`low223-1430`](lean/2027-01-01-incremental/low223-1430/CHECKED-MODULES.json) | 18 | Complete local [14,30,22] physical terminal. |
| [`low223-627`](lean/2027-01-01-incremental/low223-627/CHECKED-MODULES.json) | 63 | Complete local [6,29,27] physical terminal. |
| [`low223-630`](lean/2027-01-01-incremental/low223-630/CHECKED-MODULES.json) | 17 | Complete local [6,30,27] physical terminal. |
| [`low223-dispatch`](lean/2027-01-01-incremental/low223-dispatch/CHECKED-MODULES.json) | 1 | M3Graph.PhysicalNumbering.physical223_exclusion: all eight actual low223 graphs, algebraically closed field, actual physical numbering, minimal exact tape of length at most21. |
| [`odd-matching-partial`](lean/2027-01-01-incremental/odd-matching-partial/CHECKED-MODULES.json) | 79 | Exact physical [6,6,6] odd matching prefix with explicit maximality, plane8/plane7/exact6, old-empty ranks, d2/e3, rebase and active original-axis support4. Full odd matching residual exclusion remains uncompiled. |
| [`regular-conductor-partial`](lean/2027-01-01-incremental/regular-conductor-partial/CHECKED-MODULES.json) | 227 | Verified fixed I4 wrappers, q5 I5 R2 f(theta)=0 semisimple and Jordan terminals, and shared local rank/quotient/geometry primitives. Remaining f(theta) nonzero and global forcing are not compiled in this snapshot. |
| [`two-triangle-partial`](lean/2027-01-01-incremental/two-triangle-partial/CHECKED-MODULES.json) | 158 | Checked [14,11,7] two-triangle prefix including group/coloop foundations. Full physical exclusion not compiled. |

Total added checked Lean source files in dated snapshots: **2082** (some sources overlap across prior snapshots). Exact body packs are counted as one source file each; the original bodies are not separately claimed compiled. In the odd-matching package, exact pack membership and source-body hashes are supplied.

For replay, use Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b), Mathlib bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04, and the existing [foundation replay plan](lean/foundation/REPLAY.md). Each dated component has source hashes and an import inventory. The inventory identifies names not present in the archive and direct external names; name presence is not a dependency hash guarantee. Several component snapshots use overlapping module names and local import layouts. Resolve exact dependencies and reconstruct a single coherent source closure before attempting a fresh build, rather than importing overlapping snapshots together. A fresh aggregate build has not been run. The completion gate is an unconditional theorem of the exact public AB interface over arbitrary fields and finite indices, followed by a fresh full transitive audit.

## Earlier snapshot (30 December 2026)


All evidence below refers to **previous local Lean runs on the pinned compiler and Mathlib**, not a new unified build of this public source archive. Source-only snapshots have been checked against the exact cited source manifests. The allowed transitive axioms in the completed audits were exactly subsets of [propext, Classical.choice, Quot.sound], with no unresolved dependencies or sorryAx. A local audit does not discharge the mathematical or formal premises of another component.

| Directory | Verified scope | Prior verification |
|---|---|---|
| lean/foundation | Exact Brent tape, native slice linear algebra, credited floor 21, rectangular hyperplane lower bound, physical point capacity | Source closure 271 modules. 38 rectangular/point modules freshly rebuilt; all 381 local declarations checked transitively. Prior Ivanov 194 modules, all 1,843 declarations checked. |
| lean/sharp-plane-snapshot | M3SharpPlane.sharp_plane8 | 19 fresh modules; 118 displayed transitive standard-axiom receipts. |
| lean/coefficient-capacities-snapshot | Sharp literal span capacities in dimensions one, two, three; weak ordinary span four and literal span five capacities, native supporting bounds | 144 fresh modules (141 original source bodies, one exact-body split), 1,598 local declarations fully audited, no unresolved dependencies. |
| lean/no-conic-snapshot | M3NoConic.generic_no_quadric_open, generic_mask_square_six_open, generic_no_smooth_gauge_open | 7 fresh canonical modules, 58 original source bodies, 550 declarations fully audited. |
| lean/weighted233-snapshot | M3Weighted233.physical233_exclusion | 11 fresh canonical modules, 74 original source bodies, 1,577 declarations fully audited. |
| lean/high222-snapshot | M3High222.physical14_11_1_impossible, physical7_10_3_impossible, physical10_11_3_impossible | 20 fresh canonical modules, 165 local declarations fully audited. |
| lean/exact-five-code-snapshot | M3CriticalFive.shared_exact_five_impossible, abstract code contradiction | 9 incremental kernel-checked modules, 27 explicit transitive standard-axiom receipts. |
| lean/twin-saturation223-snapshot | M3Twin.twin14_physical_impossible, twin10_physical_impossible | 8 incremental kernel-checked modules, 31 explicit transitive standard-axiom receipts. |
| lean/paired-one-miss223-snapshot | M3OneMiss.oneMiss8_physical_impossible, oneMiss12_physical_impossible | 10 incremental kernel-checked modules, 41 explicit transitive standard-axiom receipts. |
| lean/residual730-snapshot | M3Low223.physical730_impossible for the canonical physical graph (7,30,27) | 99 kernel-checked modules, whole audit 1,422 declarations, zero unresolved; unified fresh replay pending. |
| lean/graph-transport-snapshot | Selected verified modules for finite reflection and M3Graph.actual_residual_numbering, sorted_exclusion_of_residual_physical | Finite/physical coverage of all 20 sorted count profiles, conditional on the explicit remaining local residual predicates; no closure of the latter inferred. |

For the strong-point theorem, M3Native.strong_point3 assumes an exact Fin3 × Fin3 × Fin3 tape of cardinality at most 21 and a nonzero physical direction with all chosen first-bank column factors in that point. It gives at most three such labels, over an arbitrary field. The rectangular theorem M3Native.rect_hyperplane14 instead concerns a 5-dimensional physical test space of a 3 × 3 × 2 tape and gives at least fourteen active labels. The literal capacity theorem M3Native.literalThreeCapacity_V (and cyclic U/W variants) assumes an algebraically closed field, exact Fin3 tape of length ≤21, and chosen literal coefficient span dimension ≤3, and bounds its label count by 5. The global arbitrary-field scope of the intended theorem uses scalar extension, not an unexplained closure assumption.

The physical graph exclusions assume actual exhaustive station numbering, a genuinely minimal exact tape, and the stated graph equality where applicable. These are separate local assertions about a hypothetical tape; they are not proofs that the hypothetical tape never exists.

## Exact receipt identifiers

The following are SHA-256 identities of the respective previously checked manifests/receipts. They are provenance identifiers, not a substitute for checking the source or rerunning the proof.

| Scope | SHA-256 |
|---|---|
| Strong point + rectangular source manifest | 7b67439a943e19c8316f64aa697bb6a1f2859fa6a35f644a692241dbfedb2446 |
| Literal cap3 fresh complete manifest | 3264ad2fa6c32d5e14a503d104fb348ba90c73324aaca8dd0b491f8bfabe2d4a |
| Literal cap3 final fresh audit receipt | b6d47f5e0b8010593ee39f7528089db0e2f6711bf51f64b6f6c784e163246bfc |
| No-conic fresh complete receipt | fcb925de26628f0fa42357e2527da46f009892596d828b99e0439ec265441ce7 |
| Weighted233 fresh complete receipt | 71cee2d7d680aa13d0c6ab292f5020fef7550fe5f51c6a6256cb0891685ab595 |
| High222 fresh receipt manifest | 8b7a7fe973c599041f60b2042dc84e490a5701a2bdc86dac7afcb9967a24d00c |
| Exact-five code source/object manifest | 9344c93afbb4e248c4d3135605caffa0e5fa810b90afc796902fbff1e38c7d45 |
| Twin-saturation source/object manifest | d9e95676f47ffc1ed7fb84776309b4d48052661761be537877116e8c9530ba90 |
| Paired one-miss source/object manifest | 7388f4e2f6a7f69dae69cbf55d27dbbd5504e9943d7b68dd24d674c6b131f59b |
| 730 whole declaration audit | 5488166063e91d86b47e9d2c32aa7fdd659d4e9956d3e42f180c99085555472f |
| Finite transport selected source manifest | a2be199945043c7b974b6f2359c23c0b9998aeab00657b6393ec327b707cad72 |
| Ivanov port source/verification manifest | 496f309008aa79f41ba503b02f400e7b751d1d256710ee72a15c55727cd52745 |
| Ivanov port proof object manifest | 73207bd0781bfe408e4bd0470c85e3bfaa0a0c2f1d98abee6c72968ab7242755 |

The per-directory SOURCE-SHA256.txt manifests refer to the files in this archive. The canonical source-body provenance JSON files record the original module names, source hashes and pack membership. The direct-import object identities retain module names and SHA-256 identities only, not private file locations. **Do not infer standalone buildability** for the snapshots from the fact that their original local imports were checked. Each inventory enumerates unavailable project modules. The foundational source closure is statically complete; its archive-level replay has not yet been executed.
