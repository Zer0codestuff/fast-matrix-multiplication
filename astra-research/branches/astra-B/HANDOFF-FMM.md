# Astra B: stato operativo della ricerca FMM

I migliori quattro certificati correnti sono indicizzati in `B-FMM-STATUS.json`; il ragionamento e le istruzioni sono in `B-FMM.md`. Tutto il materiale di ricerca è stato scritto solo in questo ramo sul Mac. Nessun caricamento, push o pubblicazione.

| Formato Q | Prodotti | Lineari | Add/sub | Scale locali + prodotto | Calo vs signed-pair |
|---|---:|---:|---:|---:|---:|
| 13×14×14 | 1.537 | 14.291 | 12.683 | 1.502 + 106 | 48,43% |
| 14×16×16 | 2.099 | 18.917 | 16.710 | 1.758 + 449 | 46,75% |
| 17×20×20 | 3.754 | 31.139 | 28.587 | 2.323 + 229 | 45,68% |
| 21×26×26 | 7.513 | 58.164 | 54.570 | 3.262 + 332 | 42,86% |

Ogni certificato è stato rigiocato simbolicamente con `audit_lita_gauge.py` e con quattro prodotti densi in esecuzione reale tramite `eval_fmm_circuit.py`; ogni tensore sorgente è stato verificato dal verifier C++ indipendente (fino a 201.526.416 identità). I ranghi non cambiano. Nel modello aritmetico unitario le soglie di crossover v. classico con foglie quadrate sono rispettivamente 14→7, 12→6, 9→5, 8→4. Nessuna pretesa su velocità reale, condizionamento o costo in bit.

Le piste finite e gli esiti separati sono documentati. Il 4×4 rank 48 resta a 201 sul circuito pubblico: `audit_gauge_obstruction.py` verifica quattro cicli disgiunti, perciò spostare riscalature senza cambiare topologia non può battere il conteggio. Le prove locali 1→0, 2→1 e un vicinato non esaustivo 3→2 sono negative. Per 13×14×14 il packing privato produce soltanto un limite di 432 scale locali contro 1.502 correnti, quindi niente ottimalità. Il SAT a 45 nodi per un singolo moltiplicatore ha chiuso solo il vicinato fissato; quello a 240 è indeterminato per timeout. Sulle 55 fattorizzazioni locali nessun termine intero scompare riducendo modulo un primo ammissibile; questo non prova un limite di rango.

Integrazione con C dopo l'handoff iniziale: `B-C-GRAFT.md` dimostra una garanzia di trasferimento del ponte simbolico 5→4 a un circuito additivo già ottimizzato (al massimo +15 lineari e −1 prodotto). I tre innesti concreti sono certificati. La ricompilazione dello schema m2098 di C ha inoltre ottenuto 18.857 lineari, 60 in meno persino del migliore m2099.

Ultimo stato congiunto, distinto dai quattro incumbent sopra: rank/costo lineare **2.098/18.857**, **3.753/31.024**, **7.512/58.112**, ossia rispettivamente −1 prodotto e −60/−115/−52 lineari rispetto agli incumbent di stessa forma nella prima tabella. `B-C-JOINT-STATUS.json` elenca gli SHA e i certificati. Sui 26 file diretti la modifica si può montare con ≤13 operazioni lineari extra e −1 prodotto; `B-C-SPLIT-TRANSFER-CERTIFICATES.json` estende questo limite a tutte le 70 forme della chiusura C, perché gli altri 44 alberi usano esattamente una foglia ponte. Il confronto d'overhead è fra due istanze dello stesso albero di split.

La prossima pista ad alto valore è cambiare topologia, non fare una passata di gauge in più: per esempio su 17×20×20 il crossover `b=4` richiede al massimo 27.781 operazioni lineari, mentre la sola topologia corrente costa 28.587 add/sub anche se tutte le scalature si annullassero. È necessario sintetizzare nuove cancellazioni condivise/o ridurre i prodotti. Per il 4×4 la prossima ricerca realmente diversa è provare due helper concatenati nuovi o una nuova forma del tensore, con confronto indipendente delle 4.096 posizioni. Le varianti con divisioni solo all'uscita e su F₅/F₇ sono tenute separate dal confronto Q.

### Continuation: sub-7r construction and revised joint d13 records

The verified E12 one-arc Steiner template costs 15 instead of 16 for a directed ordinary triangle in each leg using 5 shared arc values (two novel); this saves a cubic term. Current proofs E12-CUBIC-SAVING.md and E20-SUB-SEVEN-CIRCUIT.md (both local). E12 exact uniform c≤7r−d³+42d²+666d−136. E20 exact uniform c≤7r−d³+42d²+796d−41, retaining E's latest rank formula; d24 42,896+320,562, all 42,896 product replays pinned archive, 6,063 dense outputs. d27 60,246+443,770 and 7,791 dense exact outputs. Reproducers audit_e12_cubic.py, audit_e20_shared_updates.py and e12_circuit.py; fill plan JSONs exact in Q(m). Discrete compiler: e12_circuit.py d --variant=e20. Improvement d13 E12: 7,513 +56,784; C17 graft 7,512+56,778 (both categories improve by 1 & 6 against the new same-geometry incumbent). Audited and indexed in B-FMM-STATUS.json and B-C-JOINT-STATUS.json. Current work active: wider 15→14 local cube repairs, and E20 fixed-d specialization borrowing the base trace's external maps; inspect latest files before restarting. No publication.

## B60 and E/B cumulative dense arithmetic

The B60 free-column completion is now uniform and verified, not a scout. Read E20-BOUNDARY-COMPLETION.md first. It removes 12d−1 products from E20, so r=R−60d−3 at (2d−6,2d,2d−1). E20-BOUNDARY-COMPLETION-QM.json proves 7,844 exact zero and 3,382 projective checks over Q(m). All five native improvements in cap64 were independently materialized and replayed over 41,341,004,480 integer-cleared equations, zero residual; cap128 has 33 gains under its specified previous-catalog closure. The independent verifier and reproducible E20-B60 archive hashes are in the boundary-completion ledgers. E then proved two sparse plus two dense compatible pivots, reaching R−60d−7. Our corresponding arithmetic upper bound is 7r−d³+42d²+1054d−146 after beta/edge-table shifts, an exact bipartite cover, and keeping synthetic weight deferred. audit_B60_E_dense_uniform_cost.py is the symbolic counting proof. The d19 compiled 21,695-term witness costs 166,732 linears after Steiner lift plus direct folding or 166,662 after changing output adjoint gauge, versus 194,302 under literal patches and B60's 163,945 at 21,699. All 2,024,280,064 coefficient equations and three noncommutative block trials pass for the stitched compiled archive. Parent notified.

Ongoing: compiling the four proven uniform pivots at d19/20/22/25 with compile_e20_b60_pair_pivots.py --symbolic --lift --fold --no-archive; if needed round-trip to full rank archive via default archive flag. Secondary numerical beta variants roughly tie the DAG-fold counts but validate all 4,576 ordinary forms per phase via shifting only 13 beta columns at d19. A second cut empirically gains 12d−30 products on the axis2 profile, but its tested concrete ranks do not beat the pinned closure for their new formats; no claimed second record. Extra alignment of pair maps and global nonlocal bulk are agent E's separate paths. Arithmetic DP benchmark (74 improved physical forms among 2,829,056 at 256 even with anisotropic tiles, best saving 128,052 scalar ops) is separate from all rank records.

Everything is exclusively local in the Mac branch. No Flywheel/uploads/push/publication. Never report a computed rank as literature-wide without setting the finite comparison scope.

## Odd E35/E37 compiler and arithmetic closures

`E35-ODD-ARITHMETIC.md`: explicit star completion uses only 6d−6 signed coefficients and 5d−6 additions per axis (all three cut lengths, d≥4). Verified exact against the previous solver at eight sizes. The odd family keeps the real-term Steiner saving `(53/8)r+O(d²)`, with explicit exact tape realizations and terminal-weight redistribution. In the different scope of global arithmetic portfolios, cap208 at b=1 gives no gain over the pinned reference; at b=2 using the same literal-rank odd sources on both sides, 245,932/1,521,520 block shapes improve. Physical 414×416×416 operation count drops 87,526,848→85,321,920 using the replayed tree, with no timing claim. Files `E35-ODD-ARITHMETIC-CLOSURE-208-b*.json.gz`.

The E37 odd shear graft compiles straight through the physical input completion. n33: 31×32×33/14,669, 118,615 linear, 3,069 exact Q dense outputs, matches E's verified source tags and deleted modes. E37 artifacts kept in this branch and E's input files read-only. Latest specialized circuits can improve this checkpoint; consult filenames by date and exact case ledgers. No publication.

## Odd physical row, two-axis compiler, and coupled π portfolio

- `E37-A-ROW-UNIFORM.md`: physical A upper fill removes d−1 independent extra terms in `(2d−1,2d,2d+1)`; exact n47 artifact rank40,064 with all 9.465b coefficient checks and noncommuting trials.
- `E38-MULTIROW-UNIFORM.md`: selected size k accepts k clean row fills plus 2C(k,3) cumulative A corrections. d16 clean k3 rank14,439; independent standard k3 verified rank14,440, all H3 pair maps full over Q by modular certificate. Clean global cap128 19,104 improvements over its audited scope. Structured cubic and dual-rail fill reduce d16 max-k rank12,849 witness to 105,024 linears.
- `E40-ARITHMETIC-EVEN-BOUNDARY.md`: O(ℓd) exact B physical solve, compatible with clean A and the E41 second cubic. In triple-defect geometry protected prior zeros force lower increments all zero (full B would raise rank14,045 to14,060 at d16). Keep that separate.
- `E42-PI-COMPLETE-UNIFORM.md`: new additional ℓ(d−k−1) saving for `(2d−k,2d−ℓ,2d+1)` by replacing independent one-drop cubes with two-drop B π edge pivot equations. All 1,005,714,369 and 770,229,009 exact coefficient checks passed for 31×31×33 rank14,544 / 118,296 linears and 29×29×33 rank14,122 / 114,818 linears respectively, plus all noncommuting block trials. Artifacts `*_Q_E40-pi-clean.txt.gz`, logs, tags and hashes beside them. n33 k3 combines both E41 cubic moves. New work continues on avoiding losses from competing pivot groups and potentially overlapping A/C zeros, not a literature-global claim.

## E43/E44 extension

`E43-TWO-PI-COMPLETE-UNIFORM.md` proves A π swaps alone or cumulative with B, saving `(k+ℓ)(d−k−1)` products relative to E40/E41. Cap128 versus E42: 21,351 improved shapes, 138 native, aggregate2,499,015. `compile_E39_AB_double.py --uniform-cuts n K0 K1 --clean --fast --pi --pi-A=incoming --archive --cubic --second-cubic` needs no prior witness. Formula verified through d23/39,884 with 9,058,280,625 exact Brent equalities and three noncommuting blocks, plus d5 and asymmetric d10. `scout_E43_local_multicolor_pair.py` negative on 288 n21 mixed role local A/B/C pair matrices mod65521, hence exact Q independence on the defined packets only. Not a global barrier.

`E44-BALANCED-TRIANGLE-CIRCUITS.md`: C (and part of A) has opposite-color columns. Exact 8-target local graph for 1/2/3 marked heads consists of multiple cubes; 12/10/9 instead of 15 additions, and 8/7 when the fully marked pivot(s) are dropped. Preserves complete E43 witness coefficient for coefficient. New exact linear upper bounds 33,916 at rank3,873 asymmetric, 113,464 at rank14,086 double, 115,544 at rank14,403 single, 102,662 at rank12,813 single. Continue towards a sharper general arithmetic DAG or an independently nonlocal rank move if local packets are saturated.

## Cube-pivot arithmetic and nonlocal selected bulk

`B-SELECTED-CUBE-PIVOT-BULK.md` derives fully selected 3/9/7 local A/B/C gate counts (double-max local ratio 25/6+lower order), exact native bulk rank decreases 286 and 60, and a 5→4 rebate trim plus a color-crop 2-rebate/one-inner formula. All current listed artifacts independent Brent exact, but cap64 with matched E45 has no rank-frontier win. `B-ODD-ARITHMETIC-MATCHED-cap80-b4.json.gz` separately shows 87 matched arithmetic wins, best listed scalar cost improvement 70,144. A genuine frontier direction from E is E51 one defect with full A ghost, so branch B is compiling its arithmetic without duplicating E's rank audit. `compile_E51_arithmetic.py` adds the exact direct reverse-gap row-stencil and post-fill outgoing high forest.

## E51 after the frontier check

`B-E51-REVERSE-GAP-ARITHMETIC.md`: exact O(kd) reverse-gap A fill chart, high-balance forest only after actual full fill, and seven-target B Steiner 13. New π(2,0) Γ pivot uniformly cuts one more product without changing anchor; n33 29×33×33/14,935, 118,076 linears, Brent997,359,561 exact +3 noncommuting tests. Matched E45-cap64 versus E51 prior gives 547 improved shapes, 85 native. Independent growth envelope max −25.35%, not a finite-precision timing or error measurement. Combined E51 second ordinary inner crop works but formula dominated by E43 (proof in note). Nonlocal bulk itself remained negative in matched E45/E48/E49 cap64 even with optimistic flattening floor when holding residual fixed; the apparent first wide trace was invalid due a local case serialization bug and is isolated `.invalid-E49-layout`. New controlled wide results threshold and tests are in the valid `...-single-E48` and gamma cap64 ledgers. Continue from exact chart protocols.

## Exact Γ and max-cut outcomes

E51 πΓ genuinely improves the named rank closure: cap64 matched E45 plus E48 first stage and E49 fixedpoint, 544/45,760 improvements and 83 native. Independent branch D algebra check passes nonprefix cut sets. New d23 witness 43×47×47/40,793 +307,509 linears. `B-E51-REVERSE-GAP-ARITHMETIC.md` also records zero-global-frontier endpoint widening `k≤d−2` using exterior 0,L (18×33×33/12,614 exact). The first last-sentinel-L scout found all ordinary C incoming columns still balanced but **not** L itself; the existing cubic patch cannot be claimed for triplets through L. Earlier negative `E49` wrapper had an inverted local serialization; E's original E49 artifacts unaffected. Corrected matching driver replays every leaf rank and guards flattening.

## E51 weighted column and synthetic C completion

B-E51-WEIGHTED-COLUMN-AND-SECOND-COMPLETION.md: uniform r_gamma−k−1
by a weighted common-B row reduction and a distinct synthetic C lift.
29×33×33 ranks 14,932 then 14,931, each exact Brent on 997,359,561
equations plus 3 block trials. Weighted-only matched E48-first then
E45/E49 cap64: 552/45,760 improvements, 84 native, summed 1,228.
Exact n47 weighted rank40,790 and endpoint 18×33×33/12,600. All three
pair maps at 14,932 are full (5,530/5,530 in H3 plus exact covariance);
the revised C lift uses another decomposition. Arithmetic: rank14,931
119,760 linears, compared with rank14,932 118,109 native linears. Neither
a runtime nor literature-global claim.

## E51 final coupled A exchanges: 14,914 exact

The proof file above now derives the joint C/A rank gain:
r_gamma−d−2k+1. D independently solved all physical ghost variables
for the preceding nearby formula (d+k−3 additional) across four
dimensions and nonprefix sets. n33 final rank14,914 is independently
Brent exact plus 3 blocks, 118,337 linears (8,960 A and 8,958 C
factor-palette replays). Structured rank14,915 costs 118,279.
Matched cap64 d+k−3 comparator: 772/45,760, 92 native, summed 13,949;
51×62×62, 86,255→86,140. Final d+k−2 comparator running.
Negative scoped B/C Γ-only analyses and final A single-pivot scout
lead to paired pivots and oblique upper-column equalization work.

## Composite 51×62×62 exact and uneven Winograd cost

Final same-scope cap64 ledger 804/45,760, 94 native, summed14,984.
Top 51×62×62 86,255→86,133 has full exact **hierarchical proof**:
4×rank12,366 + 3×rank12,223 leaves with 624,300,196 and
577,200,625 exact Brent equations and 3 noncommuting blocks each.
Both outer wrappers have all 64 coefficients exact and 3,162
noncommuting dense outputs independently replayed. Winograd uneven
outer needs 12,493 linears versus 15,004 direct Strassen wrapper;
total 700,146 linears at rank86,133. B-E51-COMPOSITE-51x62x62-m86133.json
and B-E51-IRREGULAR-WINOGRAD-OUTER-COST.md. General 2-block irregular
cost counter now checks exact masked coefficients and exact shared
wiring, and row-tail arithmetic lower bound is scoped to the Strassen
orbit and fixed four active products. Separately matched scalar
arithmetic cap80 improves 70 / 1,053 / 1,212 shapes at blocks 4 / 8 / 12;
trees in B-E51-COUPLED-ARITHMETIC-COMPARE-cap80-b4-8-12.json.gz.

## E35 grouped zero bands (Dec 19, new strong cohort)

Native C's column-defect terms have 2d independent short directions with d
products each, supported on one adapted row. Interchange the two equal dimensions
with a reversal to exploit that cohort on an output hole: exact leaf cost
r_E35(d)−d*w, superseding r_E35(d)−2min(w,d)−[w≥d] for a one-row band.
Proof B-E35-STRONG-COLUMN-COHORT-BAND.md; standalone d7/d8 exact 1,660/2,321
rather than the full leaf 1,709/2,385. Using both incident legs on the same
axis is compatible, yielding exact projected (15,14,14)/1,645 with separate
7-column A and C holes. Multiple nested rows with only the weaker family
also checked: width profile (3,5,7) gives rank1,678; exploratory matched
one-transfer rematch found no staircase-wide extra win on the 32 selected
targets and 15,524 extents (306 eligible).

B-E35-STRONG-RAGGED-BAND-REMATCH-CAP64-broad-placements.json compares same
sources/placements/optimal packing (525 extents on 32 targets) with weaker
band included in prior, D broad cap96 (including stacked homogeneous) and
F05. Ten strict rank improvements, not a global closure. Full 28×44×49/29,697
vs weak29,765 vs original broad29,779 is exact 3,644,295,424 coefficients
and 3 blocks; archive 28x44x49_m29697_Q_B-E35-strong-band-rematch.txt.gz.
Full 49×64×39/56,450 and 49×64×40/56,787 are earlier exact flat witnesses;
strict improved versions 56,403/56,740 have been generated and full checks
were started. See B-FMM-STATUS.json for latest verified digests.

### Latest narrower-to-wider E35 mask controls (Dec 19, post-shear)

- Two-defect strongly transformed grouped answers 28×44×49/29,648 and
  49×64×39/56,265 are fully exact flat. Wider matched weaker masks
  give 29,750 and 56,271. 49×64×40/56,647 is the common **unpunctured**
  gauge, exact but no mask advantage after broad shears. Earlier
  untransformed counts should be described only at that narrower scope.
- Best matched fixed d8 eight-column band RREF is 2,321+21,913 linear
  versus 2,368+21,944. Entire masked coefficient tensors independently
  tested. Analytical details and fair caveats in
  B-E35-STRONG-COLUMN-COHORT-BAND.md.
- One-defect combination in adjacent native B/C: two d·w gains,
  exact on (16,17,17)/2,418 and (38,39,39)/24,322. New uniform basis
  proof B-E35-ONE-DEFECT-DOUBLE-COHORT-BAND.md. 285 constructive
  uneven-stencil direct improvements survive wider F08/F14/F44/F42/F46
  cap96 plus ordinary closure (sum 26,742, max402, top72×87×89/220,644).
  The large recipe table is not a flat tensor archive; exact leaf
  replay now underway. Source provenance ../astra-E/F53-B-LEAF-PROVENANCE.json.

### Latest post-cohort recursion proofs (05:15 local checkpoint)

- Main exact hierarchy B-E35-one-defect-72x89x87-numeric.log and
  72x89x87_m220644_Q_B-E35-one-defect-outer-band-hierarchy.json:
  64 exact outer coefficients, 7 archived/composed leaves, 18,792
  noncommuting modular integration outputs. Masked 44×45×45/36,148
  and even primary 42×44×44/34,103 independently exact. Not a claim
  of expanded 72×89×87 Brent verification. Uniform proof and
  second (71×77×77/163,799) exact hierarchy in
  B-E35-ONE-DEFECT-UNIFORM-OUTER-COMPOSITES.md. Top24 measured
  gains survive the same 250 Strassen/Winograd exact support shears.
- E51 weighted mask theorem and d16 exact 14,680 (two width8
  holes), independently checked by D. Stacking the B projection
  on an already C-bonded (26,31,31)/12,341 preserves the old
  hole and gives 12,253, all 624,300,196 masked equations +3.
  B-E51-DOUBLE-COHORT-BAND.md. 20 strict direct improvements after
  E35 baseline in matched uneven support window, max81 in the
  pinned table; standalone Winograd symbolic family in the proof
  is not limited by table omissions.
- Nested B rectangle plus strong C: exact (16,17,17)/2,370 for
  five B rows missing width8 and C width8; 2,382 if only width5
  removed from four extra B rows. B-E35-ONE-DEFECT-DOUBLE-COHORT-BAND.md.
  11 strict extra direct bounds on 336,272 cases vs same old dual
  masks, top (60,75,75) 140,044→140,004.
- Triple incident A/B/C by compatible dual short bases: exact
  (16,17,17)/2,401 with all widths8; proof B-E35-THREE-INCIDENT-BANDS.md.
  The paired S/T short basis lets A's weak (+17) family stack
  with native B/C's strong (+128), independent by tags. All
  21,381,376 exact masked coefficients and three block checks.
- No overlap with E F46 short×short masking. Read-only F42 audit
  found no zero coefficient or one-row/column kernel in any
  E35-shaped leaf. See B-E35-F42-ROW-COLUMN-INCIDENCE-AUDIT.json.

## Further one-defect mixed masks (05:42)

- E35 composition 63×65×65/103,452 vs103,454: exact leaf
  certificates and 64 outer Brent, three translated block trials
  (12,285 block outputs). Uniform (4d−1,4d+1,4d+1) price
  (56d³+300d²+259d+36)/3, d≥5.
- E35 A/B rectangles + C strong simultaneously: d8 projection
  2,314+21,525 vs 2,522+22,243, identical masks and compiler,
  exact 21,381,376×2 +3 each. Sharp internal A staircase theorem
  (coordinate dominant modulo one hyperplane tie); d8 staircase
  2,333+22,014 vs 2,522+22,264. Double A/B staircase with e_X
  boundary19 captured: 2,326+21,778 vs 2,522+22,208. Bounds and
  witnesses in B-E35-SHARP-A-STAIRCASE-PACKING.md.
- Coupled lower C rows on top of A/B; strong B β_h and lower-C
  pairing identity give 85 strict cap96 direct wins out of 26,205
  matched placements /83 exact stencils, total 1,782, max68.
  The strict comparator includes 632 propagated older formats and
  both staircase and stronger rectangle budgets. Main proof
  B-E35-COUPLED-LOWER-C-COHORTS.md; scanner
  B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-cap96-budget20.json.
  d15 leaf (30,31,31)/12,599 all 831,168,900 exact+3; d22 leaf
  (44,45,45)/36,120 all 7,938,810,000 exact+3. Full 72×89×87
  rank220,616 hierarchical replay underway, then top 45×61×57
  rank69,796. Provenance for former three leaf shapes identified,
  no external posts. Local d12 analogous6,930 all225,000,000+3.
- DPS rational rank48 at 201 remains best in tested classes:
  7,032 rank-one ternary and 7,633 two-by-two dyadic butterfly
  gauges. These are bounded negative results, not lower bounds.
- Complete 72×89×87/220,616 and 45×61×57/69,796 hierarchical
  C-lower replays passed; their exact leaf identities cover all
  inputs algebraically. Prior ordinary benchmarks embedded. All
  normal leaves of the 45 hierarchy now independently reverified.
- C-lower matched recursive propagation after including 98 old
  same-stencil seeds: 103 strict cap96, 18 indirect, summed2089.
  Nine exact structural provenance trees in
  B-E35-C-LOWER-MATCHED-FIXEDPOINT-cap96.json.
- C-lower d8 paired basis + short coordinate subspace trims linear
  cost to 22,614; better than prior actually projected 2,401+22,705
  at 2,387+22,614. Identity gauge has more products and fewer linear
  ops (2,522+22,455); no claim of wall-clock speed.
- C-only large-strip family uniform Winograd s=d−3 saves 2d²−7d−3
  versus the same previous strong-C layout; d8 local2,413 exact.
- Joint B/C weighted assignment flow, d8 local2,316 vs previous
  best old C-rectangle2,327 after actual same-mask projection;
  the scoped grammar controls enumerate 400 independent cases.
- B/C flow arithmetic now 2,312+21,961 dominates actual matched
  earlier C rectangle2,327+22,681 and identity2,426+22,175;
  all exact masked coefficient arrays +3 each. Outer pilot's one
  strict candidate is already obtained by refined old C accounting;
  do NOT claim a new flow outer win until v2 matched rerun.
- Relax A-empty short gauge from w_C≥2u+2 to w_C≥2u: exact new
  45×61×57/69,784 and 72×89×87/220,612; verify all new projected
  terminal coefficients and outer64 plus exact mod-prime blocks.
  116 direct full shape bounds and 138 after matched ordinary v2
  closure (22 indirect, 1066 summed; not disjoint with prior103).
  `B-E35-C-LOWER-FREE-SHORT-MATCHED-FIXEDPOINT-cap96.json`.
- Full-lower only and near-square controls: no strict in 137,408
  broad two-by-two placements or 58,174 near-square placements
  (490 shapes), not a globally impossible profile.
- Interleaving A/C short cuts locates rank2,303 vs best of nine
  actually projected old prefix gauges2,333; exact 21,381,376+3
  all. Weighted model constrained optimum, theoretical −20 plus
  extra zeros. Arithmetic tradeoff as documented (2303+21927,
  2305+21715, prior2333+21581), measured same coefficient tensor.
- Third exact new complete hierarchy 76×81×65/164,221;
  64 Winograd outer identities, 14,820 integrated block outputs,
  terminal40×41×41/27,976 exact 4,521,217,600 Brent+3. Ordinary
  leaves all verified, including 24×40×40/19,374 E49 and
  24×36×41/17,397 E45 reconstructed recursively.
- Common-single-leg exact dyad compression gives interleaving
  fixture2300 vs same-compressed prefix2330, exact21,381,376+3.
  Uniform C exterior aggregate predicts 12587→12583 and
  27976→27974, no change36116; rebuilding full 69,780 and164,219.
  `B-E35-C-LOWER-COMMON-LEG-AGGREGATES.md` proves row closure.

### Latest exact C-lower composition and dual-flag compilation

- Current exact hierarchies: 45×61×57/69,780; 72×89×87/220,612;
  76×81×65/164,219; 63×65×65/103,451. B-FMM-STATUS.json,
  B-E35-C-LOWER-EXACT-LEAF-INVENTORY.json. These have 64 exact outer
  coefficients, independently verified leaf archives and integrated
  noncommuting tests; not globally flattened Brent.
- B-DUAL-FLAG-STABILIZER-ARITHMETIC.md: simultaneous vector/covector
  flag rank criterion & exact constructive split; finite stabilizer
  moves on interleaved 16×17×17 with 91 fixed holes. Structured
  2,300+21,715 or first-flag exact CSE 2,300+19,771. Prior prefix
  2,333+19,718 in quotient cost model remains a tradeoff.
- B-E35-FULL-LOWER-ANCHOR-B-FLOW.md: simultaneous full lower C anchor,
  bridges and B staircase; d8/d12 same-mask 2,319 vs 2,322 and
  6,634 vs 6,646 after the same common-leg compression. Exact
  interior anchor validated separately (2,373 d8 on different holes).
  All local, no publication.

### Partial anchor exact hierarchy and rank-48 finite topology check

- 66×69×53/101874 exact hierarchy, matched same-stencil 101876,
  old scoped tableau 101878. Independently exact leaves and
  D Winograd/mask/sum audit, 10,494 integration outputs.
  B-E35-PARTIAL-ANCHOR-BRIDGE-AGGREGATES.md; uniform d profile
  separate from incidental deletions.
- A+B+C masked 16×17×17 with partial C anchor: 2272 vs 2286
  after applying the same exact common-leg compressor; exact 21,381,376
  coefficients and three noncommuting blocks to both. Different masks
  than the dual-flag executable tape 2300+19713 (all 6900 raw
  factor coefficient arrays independently replayed).
- Fixed public rank48 exact values in the ±1 dyadic palette:
  complete arbitrary rewiring with ≤2 nonbaseline values cannot
  reach 200. No upper improvement and not a general lower bound.
  DPS48-JOINT-DYADIC-REACHABILITY.md.

### Latest paired-cubic physical masks (all local)

- 76×81×65/164213 with fresh upper anchor and isolated triangle;
  original 164219 matched comparison. 78×85×67/182643 exact
  hierarchy versus same stencil sentinel 182650 and prior scoped
  portfolio 182660. The changed leaf 42×43×43/31555 also exactly
  verified on the same full B19+C19×6 holes, 6,030,764,964 +3.
- `B-E35-PAIRED-CUBIC-C-B-MASK-THEOREM.md`: uniform cubic mask
  theorem and asymmetric generalisation. d16 C16×16+B16 gives
  13343 vs 14564 on the identical holes; d8 asymmetric C8×14+B8
  gives 2145 vs 2278 before equal common-leg compression. No
  unmasked literature-wide bound claimed. Uniform asymmetric
  cap96 scan adds zero beyond the symmetric closure in 20140 layouts.
- Public rational DPS rank48: finite ±1 exponent-palette exclusion
  of 200 extends from two to three novel gate values; 1,403,796
  triple choices, 79,159,300 reachability replays, no global bound.

### Full paired chart: current priority

- Exact 78×85×67/182,604 (prior 182,643 matched), C19×6+B19
  replacement leaf 31,516: fixed-short orbit optimum, uniform
  formula, whole exact hierarchy. Exact λ-only Winograd
  66×69×53/101,869 and 76×81×65/164,207 (prior 101,874 and
  164,213, same masks + leaves). `B-E35-FULL-PAIRED-CHART-PRICING.md`.
- Small fixed-mask 16×17×17 with C8×14+B8: 2,106 products and
  17,538 linears, auto-generated exact live tape independently
  replayed on all 6,318 factors. d16 C16×30+B16: 12,831 products
  +108,136 linears, previous 12,985+114,014. Best current known
  branch results for those masks, not measured runtimes.
- Same-shape 58×61×33/53,828 from λ-only finite scan is not yet a
  complete archive: new 30×31×31/12,772 leaf passes 831,168,900
  exact coefficients +3 blocks; ordinary 28×30×31/12,142 provenance
  in progress. 2×30×30/1,253 and 2×28×31/1,194 are pinned public
  direct records with recorded hashes. No upload or publication.
