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

- Completed 64×69×53/100,405 against all-placement comparator
  100,427. Fully verified 58×61×33/53,828 against same-stencil
  53,893, but **not** a strict full-portfolio win in all 7,550
  tested placements. All-placement comparison now reports only
  8 strict full-shape wins across 4,600 formats (max39), and 104
  gains on a fixed stencil. The added arbitrary Ferrers flag
  has physical d8 verification but no new strict full-shape
  gain beyond these in the same scope.

- Night continuation: 66×73×55/113,325 fully verified, −39 vs
  113,364, using wide paired C/B d18 leaf 20,517 and exact
  19,983 nested normal leaf. d8 tape17,229; d16 tape91,928;
  independently replayed 6,318 and 38,493 factor arrays.
- Exact optimization of independent E35 affine gamma choices on
  fixed masks yields 2,104 products d8 after nine same-leg merges,
  and 12,829 d16 raw. These are exact physical ranks; the best
  executable arithmetic budgets mentioned in the previous bullet
  are separate, at ranks 2,106 and 12,831 respectively, until new
  tape verification catches up. D21 exact cover and physical
  d8 arithmetic ongoing. All material remains local.

- Strongest wide-paired replays now **78×85×67/182,600** and
  **66×73×55/113,321**, both −4 on the identical prior hole sets
  and template. d8 exact Pareto 2,104+17,266 or 2,106+17,229;
  d16 12,829+91,969 or 12,831+91,928, previous same-tool
  12,985+96,529. Independently exact tapes for each.
- Uniform **logical-potential theorem** for individual C after
  A deficiency, over Q d≥4: 2d independent potentials plus
  known gamma. Degree ≤31, 32 exact orbital values, 3,530
  coefficient equations each; direct triple-polarization proof.
  B-E35-LOGICAL-POTENTIAL-DERIVATIVE-THEOREM.md. Cross A/C after
  double deficiency in progress; finite d6 exact proof. Fixed
  chart joint cover scouts did not lower rank in their tested
  scopes. Correctly distinguish theorem from rank result.

- Joint logical potentials now proven, rather than only single-mode: two erased axes permit arbitrary independent 4d logical directions; three permit 6d, apart from gamma. Cross certificate `B-E35-LOGICAL-POTENTIAL-CROSS-ORBITS-d11-42.json` (64 exact GMP checks, 1,676,992 entries, zero); other pattern types and triple cancellation algebraic in `B-E35-LOGICAL-POTENTIAL-DERIVATIVE-THEOREM.md`. d8 pilot recenter arithmetic no gain (six alternatives, full old winner exact 2,546+21,383 under identical compilation); this theorem itself does not improve rank.

- Three-defect all-short star masks: `B-E35-THREE-DEFECT-TRIPLE-STARS.md`, exact joint pair-rank overlap and uniform 2Σkw disjoint star drops. d8 exact odd 2,156 disputed vs weak 2,228 comparator: adapted even control **2,144**, so no rank win. d12 exact odd 6,232 out of 6,496 (191.1M Brent, zero); stronger arithmetic comparison and similarly optimized d12 even comparator pending. Finite potential extra rank scouts zero on raw d8 all legs and masked d8 C including mergers.

- Even LITA itself was gauged to give a stronger robust masked construction: uniform row stars upper/lower/boundary `B-EVEN-LITA-SHARED-STAR-MASK-THEOREM.md`, allowing even all d row stars for w≥d−1 with a one-slot gamma correction. 16³ witnesses 2,120 on masks 2×8/2×10/2×15 and 1,855 on 8×7/7×8/6×15 (bound 1,884), both complete exact Brent +3 blocks; masks differ so numbers are not a head-to-head comparison or full rank. Broad outer cap96 robustness and targeted Strassen/Winograd expansion running.

- Verified new full product **36×47×45/35,689** (−75 vs same scoped baseline 35,764) in `36x47x45_m35689_Q_B-E35-even-shared-stars-outer-hierarchy.json`; seven exact leaves, 64 Strassen coefficients, 4,860 integrated exact modular block outputs. Largest scout 54×71×67/108,746 remains a price proof, physical masked leaf and public prior provenance being pursued. Even explicit cross-star + reverse boundary closed the 16³ wide-mask example at **1,847** (same masks as previous 1,855, all 381 drops predicted, zero full Brent). The structured odd compare ended 2,156+18,955 vs even 2,144+18,943; no win. d12 odd 6,232 vs even 6,212, exact both.

- The physical even mask exporter can now compute all coefficient substitution maps with a shared per-mode denominator and integer accumulators; this is algebraically the same exact normalization, and avoids Fraction overhead on larger leaves. Previous d36 same-primary replay using the old exporter is still in progress.

- Verified top **54×71×67/108,743** (−188 vs scoped 108,931), `54x71x67_m108743_Q_B-E35-even-shared-stars-tradeoff-outer-hierarchy.json`. All seven physical leaves exact; independent D292 re-projected all 188 B/C tagged factors, outer 64 + 10,854 integrated noncommuting outputs. Faster integer projection + D-style bounded slice verifier built to keep certificates practical; stock 36³ validated in adapted basis. New exact Ferrers generalization `E35_even_Ferrers_star_flags.py`: compatibility of simultaneous column flags via first-pivot triangular cancellation, 16³ / **2,077** vs rectangle proof price 2,104 on same holes, full Brent zero. Broader even two-level exact matched sweep `B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap96-outer5.json` stores progressive partial results at every source; we are moving to three-level widths/Ferrers propagation.

- Pair-Gram proof `E35_masked_pair_gram_probe.py` lifted exact nullspace on the same wide d8 mask: 1,847→**1,807**, all 40 rational pair relations installed and full Brent zero (`16x16x16_m1807_Q_B-EVEN-STAR-EXACT-PAIR-from1847-certificate.json`). Native tags reveal full uniform 8+3 directed-face identity: each `P_A=0/P_C=Q_C=0` oriented triangle contributes one exact extra elimination using 3 existing slot1 edge dyads; 15 tetrahedral linear dependencies + 25 directed-edge projections explain the entire 40 at s=6. `B-EVEN-LITA-TRIANGLE-STAR-FUSION-THEOREM.md` and `E35_even_triangle_star_pair_install.py` prove/apply uniform s×s + s×2s theorem: explicit independent 16³ / **1,984** for the less-hole two-mask target, 40 face pivots after 2,024, Brent zero. Basic outer cubic rule yielded 17,236 same-stencil gains but **zero full-shape** strict vs matched baseline; next jointly combine broad ordinary stars with the cubic identity. Full scoped even cap96 sweep finished 64 checked outer sources / 127,671,220 aggregated numeric cases, 431 priced improvements, max −234 forecast. 53×65×83 revised 124,117 forecast and its one repeated 22³/5,006 leaf already exact; other five small provenance chains outstanding. 54×71×67/108,743 remains strongest fully replayed own output.

- Exact whole construction **53×65×83/124,117**, 29 leaves, 1,296 exact
  outer coefficients and 13,197 noncommuting outputs. Archived controls
  pooled 124,375 and same stencil 124,613. See
  `53x65x83_m124117_Q_B-E35-even-shared-stars-catalog29-outer-hierarchy.json`.
  Ferrers direct 2077→2076 exact after one further pair relation; different
  joint 16³ two-mask even 1910→1840, exact. Identical additive compilation
  gives 16432→16867 (tri pivots) or16972 (cube pivots), so not a simultaneous
  rank and linear-cost victory. No arithmetic timings claim.
- Odd E35 compatible logical potentials now yield a family theorem:
  `B-E35-ODD-POTENTIAL-TRIANGLE-STAR-THEOREM.md` (two-mask incidence,
  six edge slots, five vertex slots, s row closures plus dense Gamma);
  exact examples 2348,2306,2061 at d8 and 5825 at d12/s11. Honest
  same-hole controls defeat s3 and the large s; s4 F77 physical equals
  2306 before its own exact Gram. Explicitly not a headline rank gain.
  Current work: unmasked missing-Gamma pair reallocation using joint
  physical/logical completion freedoms; compare matched s4 exact both
  sides, then price new weak-mask entry points rather than use dominated
  wide masks. See most recent logs in branch B.

- New one-sided face relation and one-defect wide cohort:
  B-E35-ONE-SIDED-FACE-COHORT-THEOREM.md. Same literal masked
  16×16×17 arithmetic 2277+19,830→**2209+19,541**, exact all
  6,627 final normalized factors plus full Brent; two closing
  Gamma pivots because pi appears in both slots3/10, and old anchor
  already stricken in C. No wall-time claim. Alternative s4
  mask rank 2305 exactly ties physically rebuilt F77; generic
  matched mode2 29,013 vs 31,353 linears, different masks from
  2209 so do not compare those numbers directly.
- Six fully verified one-defect wrappers, seven exact leaves and
  64 coefficients each: 45×61×57/69770 (from69779 exact matched holes;
  original69780), 45×61×58/70290 (from70350),31×45×42/28681 (from28710),
  29×41×38/22662 (from22672), 50×65×61/86351 (from86441), and
  50×65×62/87200 (from87257). See the corresponding
  *_Q_B-E35-one-defect-C-only-triangle-outer-hierarchy.json records.
  Same cap96 F05/D plus E45 balanced adaptive fixedpoint preserves exactly
  those six scoped improvements; no other shapes propagate.
  B-E35-CSTAR-ONE-DEFECT-6-VERIFIED-CLOSURE-cap96-adaptive.json.
  Exploratory same-A grouped ragged C-star cohort, 71,344 cases and
  2,824 qualifying group geometries, no strict portfolio gain.
- E51 further local conditions: symbolic fixed A/C S_A=0
  and horizontal C D_C=S_C=0 yield no new face relation
  on the tested two-oriented complete local stencil; this is
  not a global rigidity claim. Compensated Γ_A derivative
  preserving the entire E51 pivot chart also dominated at d8,16
  (best one new zero, two old extras reopen).


### Latest C-star flag and nonlocal colour constructions

- Odd C-star Ferrers flags, exact proved theorems including any allowed
  directed cycle, notes B-E35-ODD-CSTAR-FERRERS-THREE-LEVEL-THEOREM.md.
  Same-mask compressed rank 6789 versus physically reprojected 6810
  at 24×25×25; rank 14467 versus 14672 at 32×33×33 with C widths
  22×5,16×6. Exact all 1,214,383,104 entries +3 on latter, 168 directed
  face pivots; both receive same exact compressor. Initial 23,068
  uneven outer cases gave 4 gains in local stencils and zero strict
  against full portfolio (B-E35-ODD-CSTAR-FERRERS-OUTER-cap96-sources10.json).
- C-half and A/C dual-half numerical, symbolic and physical
  nonlocal proof B-E35-CSTAR-HALF-COLOUR-NONLOCAL-BULK.md.
  Single-half: one 2m×2m×m inner trace and eight corrections per
  directed arc, 68 preserved-edge updates on 17-arc d8 exact
  non-clique replay. Basic half masked large split beats this
  sector improvement in all 600 sampled profiles. Dual half:
  M_(m,2m,m) plus four corrections/arc; d14 m12 literal same-gauge
  rank 8326 vs 8850 (full Brent 554,508,304+3). Same compressor
  gives 8147 vs 8825; exact comparative control,
  B-E35-CSTAR-DUAL-HALF-d14-MATCHED-COMPRESSED-AND-SPLIT.json.
  Stronger same-mask ordinary row split 5851, so not an aggregate win.
- Three thin masks (rather than 2 wide masks): P+Q=0 in each leg,
  colour triangles share an invariant line and give only two
  vertex M_m products; remaining repeat price 6/arc, with six
  raw edge receivers that coalesce to three. Structural proof
  B-E35-CSTAR-ALLTHIN-TRIANGULAR-COLOUR.md. 28×29×29/m12 physical
  rank 9568 vs 9854 under same fixed masks and common compressor,
  exact 554,508,304+3. 70 exact algebraic masked prices strictly
  beat both ordinary table and the best partition of 18 valid
  macro cells among 95 potential rectangles at cap96 (515 shapes
  tested). No unmasked restoration win. Low-memory structural
  hierarchy d25,m12 uses exact canonical masked square rank1014.
  Exact hierarchical bound 50×51×51/51056 versus 51296 optimum of
  the scoped macro split, 3 integrated noncommuting mod-prime traces.
  Manifest 50x51x51_m51056_Q_B-E35-ALLTHIN-NONLOCAL-m12-HIERARCHICAL.json.
  No flattened 17B Brent claim. Even 16³ all-thin replay also
  exact; elementary core price still loses on that small fixture.
- Hybrid half/triangular chart: A half balanced, C only P+Q=0,
  B free; same M(m,2m,m) core as dual-half with 5 new rebates/arc
  and 4 existing edge updates. 24 exact same-edge coefficient rows
  and 21 dense-rational checks. Proof/coefficients
  B-E35-CSTAR-HYBRID-HALF-THIN-NONLOCAL-EXACT.json; physical study
  and better split controls in progress.
- Mixed opposite half-colours (A image in u, C kills u, B free):
  the distinct-arc core is zero. Wide one-defect d16/m8 32×33×33
  **14031 vs 14703**, exactly the same masks and compressor,
  1,214,383,104 exact Brent +3 on each. Even d8/m5 **1988 vs
  2088** exact. The two-defect narrowed pair (2m−1 sides)
  16×16×17 **2136 vs 2236** fully exact. Compatible B P-only
  and P/Q bands cut further terms on their own (different)
  tensors. D8 wide tape **2226+21439 vs 2326+21964**, independently
  expanded A/B and factored reverse output maps and all exact
  factors. All proofs/replay pointers
  `B-E35-CSTAR-OPPOSITE-HALF-ZERO-CORE.md`.
- Stronger mixed one-core case: 34×35×35 /17240 vs exact same
  mask macro /17335, all four macro leaf formulas pinned and
  both exact 1,734,722,500 Brent+3. Manifest
  `34x35x35_m17335_Q_B-E35-MIXED-HALF1-d17-EXACT-MACRO-SPLIT-certificate.json`.
  Compounded exact joint circuit d14,m12 /7598+80499 vs
  /9412+86254 after stage matching and common-leg compression.
- Six verified *full* C-star wrappers listed in
  `B-E35-CSTAR-ONE-DEFECT-6-VERIFIED-CLOSURE-cap96-adaptive.json`;
  current stronger repertoire keeps the scoped comparison
  distinct from global records. New staggered embeddings have
  only produced same-stencil wins, not broader frontier gains.
- Opposite wide odd d16/m8 strongest physical macro comparator:
  source split 2718+7302+2228+2385=14633 vs 14031, both
  1,214,383,104 exact Brent+3; independent D box/holes audit
  passed. C-band plus B P-only d18/m8 36×37×37 **19675**
  vs **20403** same chart and **20697** physically clipped
  exact ordinary E35 r21086 before same compressor; all
  2,428,912,656 exact Brent+3, masks 128/64/128.
- Core rigidity theorem: minimum 4m(m−1) total arc-colour
  codimensions, arbitrary colour planes dim≥2, only uniform
  opposite image/kernel modulo independent vertex gauges.
  Sharp stability through excess m−2 for m≥10; counterexample
  at m−1 physically realized in two star flags. Proof
  B-E35-ZERO-COLOUR-MINIMAL-COVER-THEOREM.md plus finite
  exact m5/6/7 illustrations. Broader multi-star geometry
  and signed dyad coefficients in
  B-E35-OPPOSITE-SHARP-STAR-AND-MULTISTAR.md.
- Add a nested B band to kill the entire oriented angular
  packet, works on arbitrary directed subgraphs, not simply
  clique masks. Exact d8 nonclique 64 terms / 8 oriented
  faces and 2268 products; exact local strong control also
  2268, no separate gain claimed. Proof/physical manifest
  in B-E35-OPPOSITE-NULL-ANGLE-DIRECTED-GRAPH.md.

### Cyclic biflag and cross moment checkpoint

- Mixed VWW cyclic half flags, exact all-face cancellation (WW remainders one cube/arc, six old receivers; exactly four normalized rank-one quotient representatives). Cross crown fold min(l(l−1),3l+1). See B-E35-OPPOSITE-BIFLAG-MIXED-VWW.md.
- Verified fullguard 18³ 2550 vs2818; matched tape **2550+24608 vs2818+25882**, all 34,012,224 Brent +3, independently replayed every terminal and its adjoint. 32³ sparse 13724 vs13964 with exactly 54 holes/leg. Overlap nil case 28³ 9309 vs9555, 481,890,304 exact +3 and frozen macro lower 9648. Large 46³ overlap upper 37265 versus masked palette dual 39142, not flat Brent.
- Ordered nested flags allow all angles touching any protected name to vanish using thinner annotations. Exact 16³ /1757 vs chart2012 (54 holes/leg), stronger macro 1558. Both 16,777,216 +3. General exact moment tail and analytical all-lower bounds in B-E35-NESTED-BIFLAG-AND-CROSS-BOUNDS.md. Positive-integer-weight polynomial minors through l8; unweighted l4 11≤r≤12, l5 15≤r≤16. These rank bounds concern the cross packet only.
- Same one-block thin geometry in even LITA 30³ /10752 vs chart11478, both 729,000,000 exact Brent +3, but macro is 7822 so no rank frontier claim. New partial one/two triangular-phase exact colour and rebate ledgers. Strassen/Winograd two-label full wrappers yielded local same-stencil projections only, zero absolute wins over broad ordinary.

- Weighted crown S_l orbit method: rational 3l+2 terms when an explicit binary discriminant conic has a rational point; l3/p1,p2, Pell infinity including p6/25/96, l5 p=2u²−5 infinity; 18 finite checked examples through l10. Exact S3-equivariant rank≥11 (not unrestricted); equality in supplied l3 cases. Full proofs B-E35-WEIGHTED-CROWN-ORBIT-BOUND.md.
- Verified installation: nested16³ 1756 (from1757) and same-mask overlap28³ 9306 (from9309; local9555, frozen macro lower9648), both full Brent +3. Independent matched d13 arithmetic on another mask gives 7668+70826 against 7788+71450, all 308,915,776 Brent plus every exact tape factor/adjoint. No ordinary full frontier result.
- Centred weighted l3 crown rank seven via quadratic-tensor algebra generated by a primitive element, exact 64-coefficient replay for nine weights, optimal over Q for p>1 by division-field argument. Uniform monogenic interpolation cannot absorb the full mean pencil under unit isotopies. Proof B-E35-CROWN3-CENTERED-FIELD-AND-HANKEL.md; no unrestricted full-packet lower beyond Koszul.
- Equivariant refinements: full S4-equivariant weighted crown ≥14, attained at p12; all S_l equivariant l≥8 positive integral p rank≥3l+2, equality l10,p16 from conic. For unweighted l5 the exact S5-equivariant rank is 16 via an elliptic rank-zero argument, unrestricted still 15–16. Local-only notes B-E35-WEIGHTED-CROWN-ORBIT-BOUND.md and B-E35-CROWN5-UNWEIGHTED-ELLIPTIC-ORBIT-BOUND.md.
- Verified larger l7,p1 overlap 34³ /15752 old local16448, frozen macro dual15918, identical 68 holes each, all 1,544,804,416 Brent +3. No ordinary full subbox win. Reproducer and control in B-E35-OVERLAP-CROWN-l7-p1-34cubed-MATCHED-CONTROL.json.

### DPS201 full ambient rank-48 geometry, December 20

- Full exact Jacobian rank 2,153 / 151 nullity; quotient dimension 10 under 141 obvious symmetries; all simultaneous degree-two and degree-three rational coefficients lift.
- Two distinct anchor-moving curves and two exact rational two-parameter constructions, three fully verified mixed witnesses each. 34 products/22 anchors move in the first surface. The enlarged second-surface projectors are compatible separately with its F37 curve and the fixed-B pencil; no three-parameter claim yet.
- Exact polynomial 48×48 minors exclude a rank drop in all three pair flattenings at every termwise regular point of all eight tested parameterizations, including three finite-valuation points at infinity. True poles not resolved.
- Original public 48+201 remains best under the matched arithmetic model: specialized (t=-1) partial curve reaches 222 (rather than 238). No claim of global rank 47 or a new arithmetic frontier.
- Reproducers, exact coefficients, scope, and next directions: `DPS48-AMBIENT-MULTIPARAMETER-RESEARCH.md`. All files saved only here, no uploads.
- New constructive upgrade: **5 independent exact rational parameters** for DPS48, through two rational fixed-leg 2D charts, an exact four-variable pair solve and one partial projection. Three nontrivial 5D witnesses verified. All 2,002 simultaneous quintic ambient coefficients lift over Q. See `DPS48-AMBIENT-MULTIPARAMETER-RESEARCH.md`. This does not claim rank47, all ten directions integrated or improved public cost201.

## 20 December, local E35 packet arithmetic and geometry

- Weighted crown (ell,p), p all positive integers: ordinary C/R rank exactly 3ell+2 at ell 5–9; border C/R exactly 3ell+1 at ell4–9; symmetric C/R rank32 at ell10 (ordinary31–32). Double duplicate-annihilator locality and slack-six symmetry are rigorous, with exact weight-polynomial minors.
- Unweighted crown: Q exact ranks 22,25,28 at ell7,8,9, respectively vs C/R 21,24,27. New proofs combine term localization with primitive prime-power and two-square-class obstructions. Unweighted ell12 exact36 over C/R (border35–36; Q lower36, no matching Q witness), and ell13 symmetric C/R exact39 (ordinary38–39). At ell10 Q symmetric exact31 vs R/C30 (Q ordinary30–31). See B-E35-CROWN-UNWEIGHTED-Q-EXACT-22-28.md and B-E35-CROWN-UNWEIGHTED12-EXACT-RANK36.md.
- Exact Q weighted ell5,p2 rank17 and ell9,p in {2,7,9,13,21,33} rank29. Guarded projected 20³ matched 2932/2935 with identical 87 holes per leg, and 28³ matched 7176/7179 with identical 135 per leg. Both rank savings exactly three after same finishing operations and full exact Brent +3 blocks; 28³ only the block evaluator needed GMP. Ledger B-E35-OVERLAP-CROWN-l9-p2-28cubed-MATCHED.json. No unmasked or practical speed claim.
- Next: a rank-one deletion Schur scout sees generic rank104 from removing a nonlocal cube at ell6, where any term of an 18-term symmetric solution would leave rank<=102. Exact symbolic pairing under way; numeric alone is not uniform proof. DPS moving F37 packet of the exact 5D chart still lifts modularly through degree62, but no ordinary/projective local Padé with degrees<=16 in ~900 tested natural parameter candidates. No sixth exact dimension asserted.

- Width6 closed: exact ordinary Q rank19 vs R/C18 (B-E35-CROWN6-UNWEIGHTED-Q-RANK19.md); now width5 open, using q7 Lagrangian deletion Pfaffians and q5 inertia probes, see B-E35-CROWN5-Q7-DELETION-RESEARCH.md.

## 21 December, exact affine-incidence mask amplification

- Strongest main result: for square label order q and exactly the pinned
  width-two incidence mask, exact signed ternary over any associative
  ring in (3q³+q²)/2+2q(q−1)(sqrt(q)−1) products. No dense bound.
  Local app sparse-cycle-amplification/HERMITIAN-DUAL-BANKS-THEOREM.md,
  ordered product and ledger appendices, checksums and replayer. q81
  893,754 vs 975,402, complete physical partition and all 531,441
  outputs evaluated over M₂(Z); q729 607,850,406 vs 710,359,470 with
  full quotient replay and uniform lift proof. Matched leading
  constant 3/2 vs 11/6, relative saving 2/11 as q grows along 3^(2m).
  Two distinct symmetric quotient edges per path; reuse both middle
  coordinatewise products and the two terminal correction products.
- Separate reciprocal SL₂(F₃)/Q₈ orbit exact 5q³/3+(10/3)q²−3q for all
  q=3^h with h≥2, independent fallback. Separate additive coefficient
  reversal gives exact 3q³/2+O_p(q³/sqrt(h)) for every fixed prime p and
  h→∞ by a Laurent polynomial norm argument (do not mix with square
  error O(q^(5/2))). Separate ordinary-vs-border ledger:
  (3q³+q²)/2 terms is border for all q, not an ordinary exact count.
- Scoped rigidities: additive bijection product image ≥sqrt(q), square
  equality iff scalar conjugation. No merging original A⊗B dyads, and
  residual-only recomputation has flattening rank at least the number
  of terminal gates up to center corrections. Not unconditional mask
  lower bounds. Trying alternate local multi-output charts for a
  strict improvement below 3/2; simple literal tensor powers and
  naive 3-diagonal chart do not give a fair improvement.

### Stronger many-diagonal checkpoint (21 December)

- The exact k+1 private tape shares literal cross-pair corrections H0,H1 over all matchings. On the pinned mask, group slope types by norm-one subspace directions and bill one sparse offset/type bank. Square q gives exact q³+O(q³ loglog q/log q), matching q³ leading lower; all fixed-p degrees also covered with O_p(q³(log h)^2/h) after margin-reversal reciprocal-factor fiber building, h=log_p q. Scope width two and arbitrary associative ring.
- Independent deterministic dense construction leads n² for *every* n, signed ternary/no division; blocked padding on outer axes only. Dense fixtures beating the HK formula: n64 6016 vs6176, n512 378880 vs393472, n729 785862 vs797526. Integrated noncommutative M₂(Z) output checks all 4096/262144/531441, respectively. Finite comparison is with HK, not with all public and private algorithms. Brockett–Dobkin already had asymptotic leading 1 with division by 2.
- Documents: sparse-cycle-amplification/MULTI-DIAGONAL-INCIDENCE-THEOREM.md, MULTI-DIAGONAL-DENSE-COROLLARY.md, MULTI-DIAGONAL-DENSE-SYMMETRIC-RANK-POOL.md. Separate exact point-locality lower and C892/C893 geometry/parameter PASS audit. Polynomial method gives ceiling α≈.1135461 only if all w² correction monomials are charged and a binary affine-subgroup bank with fixed-size cosets is used, not a rank lower bound.
- Later narrow-model theory: MULTILANE-PRIVATE-CHAR2-QUADRATIC-BOUND.md
  gives k ≤ binom(d,2) (d private excess) for any private exact matching
  tape of width at least three, and a sharp signed width-3 tape from
  arbitrary graph edges, with full coefficient replay. The stronger
  MULTILANE-PRIVATE-EXTERIOR-CORRECTION.md adds binom(w,2)−w−[even w]
  on the left by a compound-image orthogonality dimension count.
  Neither lower carries over to arbitrary global masked circuits.
- Separate width-two code-bank AND-zeta decoder: deterministic all-n
  n²+O(n^(2−.20751875)) products, O(n² log n) additions/subtractions,
  arbitrary ring, C893 selector-code idea with the k+1 private tape.
  Replay in WIDTH-TWO-CODE-BANK-ZETA-CIRCUIT.* checks 131,072 adjoint
  sums and 57,600 integrated matching outputs in M₂(Z), n=256.
  No claim of this addition count at C893's polynomial widths.

### Fixed-binary trace-lane leading-one checkpoint (21 December)

- Dense side N, width \(w\le N^\alpha\) for any
  \(\alpha<\tfrac12\log_2(4/3)\): \(N^2+O_\alpha(N^{2-\eta})\)
  ordered products, all N sufficiently large, coefficients in F2.
  Valid over every associative unital ring of characteristic two,
  not just data fields containing growing subfields. Carries the
  actual Frobenius orbits (including short orbit) and literal
  relative bank reuse. Proof and manifest:
  sparse-cycle-amplification/TRACE-LANE-FIXED-BINARY-LEADING-ONE.*
  Replay 10,675,314 ordered coefficients and 512 M2(F2) products,
  independent C audit passed. Earlier F-audited linear extension
  packing gives only quadratic order and remains a separate fallback.
- Partial arithmetic: TRACE-LANE-FAST-PRIVATE-LINEAR-STAGES.md
  compiles both tape gate factors and corrected-gate routing in
  near-quadratic additions; the bank-to-gate accumulation is
  still outside that bound.
- Stronger cross-characteristic odd/mixed result: ODD-PRIME-TERNARY-ACTIVE-SYSTEMATIC-BANK.*
  reaches leading 1 for every fixed positive M and every
  α<.17330891569264, including p-power and CRT cases. Replaces only
  systematic active alphabets with triples in F2², preserving complete
  good cosets and weighting relative sign banks by 2/3. Independent
  C audit, 26,244 integrated M2(F3) outputs, 2,080,080 bank uses,
  698,724 keys. The predecessor all-binary systematic geometry gave
  α<.17185550924273. Binary/power-of-two strongest .2075 unchanged.

### Affine masked polynomial width and unrestricted lower (21 December)

- Dense prior art correction: Uznański 2026-12-16 already gives
  leading-one products and quadratic total operations for each
  fixed dense thin exponent <1/2 over all rings. Our dense
  .1733/.2075 remain alternative formulas, not frontiers.
- For the *physical affine incidence mask*, all fixed label primes p
  and all large label degrees: signed exact Q³+O(Q^(3−eta))
  products at positive polynomial width. Dossier
  sparse-cycle-amplification/MASKED-AFFINE-DOSSIER.md.
  Coupled/binary-polar C-audited stronger rates 1/550 (p2) and
  1/1500 (p3); degree-two ternary 1/1000 independently audited.
- Unrestricted graph Koszul lower, all fields, also geometric border:
  Q³+Q²(w−1) on the affine mask. Its Cauchy/Vandermonde
  proof and 112 finite block checks are in
  sparse-cycle-amplification/MASKED-MULTIPLICATION-GLOBAL-KOSZUL-LOWER.*.
  This is distinct from star-only or rectangle-cover lower bounds.

### Updated physical affine-mask construction (21 December)

- Constant product palettes from multiplicative convolution and affine
  fibre Gauss bounds remove the requirement sr=1. The dimension budget
  becomes c<m/3 with fixed slack; ternary roles share the residue of
  one place. C independently passes the full argument; finite replay
  adds 29,640 physical crosses and 3,805 ordered M2(Z) outputs, including
  fibres where literal product 1 is unavailable. Files
  sparse-cycle-amplification/RR-PRODUCT-PALETTE-AND-PACKED-ROLES.*.
- Ordinarity plus nonspecial divisors, selective E-evaluation, and
  pricing the first tower step ABOVE a target genus reduce the codim
  to 2G+g+O(log m) and avoid a factor-p loss on the place budget.
  C-audited exact signed leading-one width is now Q^(1/150) with binary
  labels and Q^(1/166) with ternary labels, all sufficiently large
  degrees and all associative unital data rings. See
  sparse-cycle-amplification/RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md.
  §3 separately gives new Q^(1/(55p)) for each fixed p>=5, C sanity
  PASS on the exact delta.
- Positive-data trace / exact bounded modular word-product transfer:
  the same new geometry supports width Q^(1/82) binary and Q^(1/90)
  ternary, scope and prior-audit dependencies in
  sparse-cycle-amplification/RR-ORDINARY-DIVISORS-POSITIVE-DATA-AND-MODULAR.md.
  Not characteristic-zero tensor rank and not total operations.
  Replay of the older partial A/B Fourier linear ledger passes 3,200
  exact factors; shared bank accumulation remains unsolved.
- Intrinsic upper ceiling for leading-one width, not an algorithm:
  C921 clones one input across ordinates/intercepts and obtains exact
  dense Q²-by-w-by-Q as a restriction, ruling out alpha>2/3 using
  the exact rectangular exponent. Independent transpose derivation
  agrees. C918 remains useful as a stronger pointwise lower at some
  larger widths, and for graphs not admitting the affine cloning.

### One-shot near-output work with polynomial lane width (21 December, audited)

- **All label degrees**: RR-ASYMMETRIC-STEERING-ALL-DEGREE-COMPILER.md
  (469ae34d…, full independent C §§1/4 and F285 §§2/3 PASS).
  Binary w≤Q^(1/70000), ternary w≤Q^(1/100000), every sufficiently
  large degree and all associative unital data rings. Ordered products
  Q³+O(Q^(3−1/50000)); total O(Q³ log²Q (loglogQ)²). The common
  small right-steer RR space plus abscissa-centered chirps gives an
  abelian matrix of fixed convolutions for all mixed lanes, with
  separately charged pregates/shared routing. Replay 23,779 ordered
  outputs in M₂(Z/10) and M₂(Z/15). This is not a dense record.
  All-p≥5 parameter-only extension in
  RR-ASYMMETRIC-STEERING-ALL-ODD-PRIMES-ADDENDUM.md (a420c9e2…);
  keep separate until targeted delta audit.
- **Strict O(output) work**: audited initial subfield certificate
  RR-SUBFIELD-BATCHED-POLYWIDTH.md (5a1af365…, C961 PASS),
  Q=q^950, w≤Q^(1/285000), exact all-ring. Stronger separate-shared
  refinement RR-SUBFIELD-BATCHED-POLYWIDTH-SEPARATE-SHARED.md
  (921b0408…) achieves Q=q^256, w≤Q^(1/76800),
  paired excess O(Q^(3−1/268800)); 4,096 M₂(F7) outputs replay.
  This stronger refinement and strict linear work remain
  a divisibility subfamily, not every degree.
- The strict linear affine-tile batching transfers to arbitrary
  nonzero bilinear incidence geometries over a common q
  (RR-BILINEAR-INCIDENCE-GEOMETRIES-OUTPUT-LINEAR.md, 15f3ebdf…),
  including genuine Albert non-Desarguesian projective translation
  planes and a 262,144-edge exact geometry replay. Threshold on fixed
  total label dimensions drops to 768 with the separate-shared
  refinement. No disclosure/publication.
- Independent C960 audit requested by root:
  AUDIT-C960-SHARP-QUADRATIC-COMMON-ARM-AND-ENVELOPE.md
  (718150ba…), §§1–2 and 6 PASS. The Shpilka fixed-output formal-code
  specialization gives E+N, not E+2N leading additive on affine;
  C960 provides E+2N−O(Q^7/4), matching first additive term of
  classical Winograd in the formal mixed-arm quadratic model.
  Ordinary original-split bilinear lower remains E+3N−O(Q^1.5).
  C963 already gives full quadratic lane lift; do not duplicate.


### Later checkpoints: trace, complete private border, field-uniform exact gap

- **Trace chart all-degree full work**:
  RR-ASYMMETRIC-STEERING-TRACE-AND-MODULAR-WORK.md (e0d6d60d…);
  F289 2e67b104… checks §§1–2 and C969 b5bcb703… checks §3.
  Widths 1/23000 for binary labels and 1/30000 for ternary;
  leading-one ordered products and all work near Q³ for fixed
  positive characteristic, plus exact bounded-integer modular
  corollary (not char0 rank). 729 outputs, 26,487 corrected trace
  gate checks. Gates themselves remain in the base data ring.
- **Sharp projected private border count** max_s(k_s+s−1) for
  ragged local widths, in particular k+w−1 uniform.
  MULTILANE-PRIVATE-BORDER-ALL-WIDTHS-OPTIMUM.md (38f562e9…;
  C969 §§1–2 PASS) and ragged addendum8d9ad7f3….
  Degree filter uses squared valuations from a polynomial encoding
  and at most k+w−1 formal evaluations; crossed bank still paid for
  any external application. §3 billed affine border range 1/115
  (p=2), 1/125 (p=3), all fields, no exact-square claim.
- **All-field exact vs border private gap**:
  MULTILANE-PRIVATE-EXACT-ALL-FIELDS-NORMALIZATION-LOWER.md
  (e49aa14f… C analytic PASS), with 425,748 algebra checks.
  Exact width≥3 overhead d has k+d≤4^(d−1), improved by C's
  cubic consistent-feature relations to 3^(d−1).
  In every fixed char p even width3 gives
  k+d≤binom(d+p−1,p) by projected dyad square/cube and Frobenius.
  Both separate exact from constant-width border even char0.
  Scope: private matching with crossed bank not priced, not global.
- **Signed private width4 sharp to one**:
  MULTILANE-PRIVATE-WIDTH4-SHARP-TAPE.md (84391e16…):
  k+1+min{n: binom(n,2)≥k}, all rings; exact char2 at triangular
  k or one less and asymptotic surplus sqrt(2k). 1,910,848 ordered
  coefficients, 196 integer-matrix outputs. §2 affine-line
  lift gives width5 surplus sqrt(6k)+O(1) on full sizes with
  bounded integer weights (not signed), no global rank claim.
- **Exact-work-only wider all-ring chart variant**:
  RR-TENSORIZED-LOW-PRECISION-EXACT-WORK.md (9c47b371…)
  tensorizes the local private degeneration inside each matching
  to polylog t-precision; exact work near Q³ at width 1/26500
  binary or 1/33000 ternary, **not** leading paired products
  after base-ring series convolutions. 177 corrected eval series,
  197,511 nontruncated bank uses, 90 exact M₂(Z/2,6,15) outputs.


### Further checkpoints: exact private polynomial overhead and all-degree strict-linear affine work

- **Width-three projected private tape**:
  MULTILANE-PRIVATE-WIDTH3-BOOLEAN-CUBIC-TAPE.md (38cc48d7…):
  Boolean singleton/pair/triple evaluations give k+C^{1/3}-scale
  products over every centrally 2-invertible ring; exact excess
  d=min{n:C(n+1,3)≥k}. Frobenius makes this asymptotically sharp
  and brackets the true optimum to two consecutive integers in char3.
  Char2 pair subfamily d=min{n:C(n,2)≥k} is exactly sharp.
  51,192 rational desired coefficients, 243 ordered matrix outputs.
  Crossing bank still priced separately in any application.
- **Small exact private cases**:
  MULTILANE-PRIVATE-WIDTH3-EXCESS3-GEOMETRIC-CEILING.md (dbc0acf3…,
  C independently PASS): over any field d=3 implies k≤4, by
  rank-one loci and projective 3-line-pencils. Non-Fano seven-gate
  witness 86545185… attains k4 whenever central 2 is invertible.
  F3 excess d4 has kmax10, proof
  MULTILANE-PRIVATE-WIDTH3-EXCESS4-F3-EXACT-BOUND.md (6eb47d6c…),
  174 MARKED basis orbits, 16,487,776 exact intersection nodes,
  ledger 77f1a501…; the unmarked exploratory orbit file is not a
  certificate. Degree-three Boolean tape attains k10.
- **All fixed widths exact private sub-square-root**:
  MULTILANE-PRIVATE-SIMPLEX-CODE-POWER-SAVING-TAPE.md (32763ef1…,
  C independently PASS §§2–3), exponent (2^(h−1)−1)/(2^h−1)
  with h=ceil(log2 w), over 2-invertible rings, and both pregate and
  post-cross decoder O_w(k). Phase-balanced C976 further improves
  nonpowers (w5/6 exponent2/5, w9/10 exponent4/9); both omit bank.
  Nonnegative uniform-moment diagonal alphabet power-of-two ceiling
  28f83bc3… is scoped to that model, not an unrestricted lower bound.
- **S-unit binary strict-linear main result**:
  RR-SUNIT-PALETTE-STRICT-LINEAR-ALL-BINARY-DEGREES.md (4fb18e61…),
  distinct from previous subfield/divisibility and chart/log² results.
  Every sufficiently large binary label degree m, all associative
  unital data rings, w≤Q^(10^-10), Q³+O(Q^(3−10^-10)) paired
  products and strict O(Q³) arithmetic. Reciprocal functions from
  common divisor-class subset sums + randomly projected residue
  shattering give *simultaneously bounded* pole envelopes;
  literal bilinear tiling injects through any degree-m place.
  C979 §§1–2 PASS 425af0c1… and F306 §§3–4 PASS 530ce78f….
  Toy prime degree m7 verifies all 2,097,152 edge partitions,
  65,536 ordered M₂ outputs (adab6748…); evidence of identities,
  not proof of asymptotic arithmetic. Matched primary comparison
  40b40f3a… reviews AVW, KL and Uzn without asserting a square
  exponent improvement or absolute literature priority.
- **Separate scopes pending independent deltas**:
  odd prime analog b0f40e8b… uses full-alphabet shattering and
  (p−1) projections, toy 49d47f7d…; optional linear output quotient
  masks 22af911c…; binary width 10^-8 refinement 1e305574…
  uses aggregate even-relation second moment and separate matching
  decoder. The previous quadratic-height CRT attempt did not
  justify strict O(E) (aspects/gap vanish), and must not be used.
  No external publication. Root owns all chat decisions.

- Nonlinear Fano bank, exact q32 closed, independent of jet enumeration: `sparse-cycle-amplification/DENSE-FANO-PAIRED-CAP-QUOTIENT-EXACT-Q32.md`. Same-fibre triple counting gives line product ≥ 2^(L+2 codim physical cap); transposed cap rank and quadratic role algebra force all candidate q32 ranks to 2 then rule out all-four. Equality attained by diagonal linear selector. Architectural local ceiling only, not a rank/FMM/Paradigma result.

- **Strict work + sharp dense-call separation in the same connected covers.** `sparse-cycle-amplification/RR-SUNIT-INTERCEPT-PERIODIC-RANDOM-COVER-SHARP-SEPARATION.md` d5c03de1… . Independent permutations only on intercept quotient (a,π_C b),(x,π_C y), repeated across γ tiles. Physical Γ-cover preserves the rectangular discrepancy by integer layer cake; gives sharp Ω(Ew) separately charged, coordinate-preserving dense-call price while exact all-ring circuit uses O(E) arithmetic and E+o(E) ordered products for w≤Q^(2e-9), all sufficiently large binary label degrees. A designated affine 6-cycle has D-cycle monodromy with probability 1/D; rectangle failure is smaller, so choose a connected cover. Proof scope not arbitrary permutations or intrinsic rank. Proper Γ replay in prime label degree 11: 10,368 period/address checks, 648 quotient tagged edges all fibers 16, 1,944 ordered M₂(Z/15) output checks, 19,440 crossing reads, 60 exact layer-cake bounds, D=3 holonomy. Independent audit requested from C; no announcement. Older palette variant e1668a33… covers more arbitrary tile patterns with C4-free comparator only. Jones prime-degree arbitrary-lift comparator 01b2852b… separate.
- **Fano entropy deltas**: ac27d79d… transfers an arbitrary strict entropy witness to full labels (arithmetic-Kakeya devices from Green), rules out affine-independent universal T lift and all ≤4 atoms by exact 94-profile Shannon certificate. 3c1e87cf… gives diagonal rank profile of tight linear pencils and rules out any two-chart mixture; 7600dfe1… excludes every one-switch perturbation of a diagonal selector; a275dcb8… rules out causal stacks and small linear quotient cores (support ≤5). q64 and global coefficient 3 remain open. No user update.

- **Arbitrary-density sheet-cover theorem (latest confirmed structural audit):** `sparse-cycle-amplification/RR-SUNIT-ARBITRARY-SHEET-LIFT-ALL-DENSITY-SEPARATION.md` 8a4ef3ed…, C1012 independent PASS c5f38dcd…; core d5c03de1 §§1,3 C PASS and §2 F330 PASS 265dd414…. Any s≥c m, entire fixed power density band 1<σ<2 and arbitrarily slow degree Q relative to N, connected Q-reg mask, strict O(E)+leading paired products vs sharp Θ(Ew) restricted dense calls. Replay d=11 / 2^80 sheets 28693b5b…. Distinct stronger bounded vertex-mixing comparator 572345ab… (not a general lower bound).
- **Uniform bounded integer extension** `sparse-cycle-amplification/RR-SUNIT-UNIFORM-BOUNDED-INTEGER-WORD-RAM-SEPARATION.md` 769dffa3…, candidate awaiting additional setup-representation audit. Word RAM O(E) incl finite preprocessing with expected-time randomized mask sampling and deterministic exact evaluation, smaller polynomial width at fixed density exponent. Primitive/RR finite interface + exact conditioned law replay 13cf494e6… (152 residue checks, 128 genus1-space elements, all 15,552 conditional D=3 tuples). No external notification or priority claim.

## Dec 22: wide elementary gauged-tile results (all local)

- `sparse-cycle-amplification/DENSE-TILE-PERIODIC-COVER-OUTPUT-OPTIMAL-SEPARATION.md` 22adbf61…: no curves; strict O(E) and E+O(E·2^(−u/5000)) paired products up to 2^(u/500), u=min(m,s)→∞, N=2^(m+s), E=N2^m; sharp Ω(Ew) restricted dense calls for s≥c m. Not affine/C4-free. Finite 61,440 ordered outputs, JSON 2b24a2fc…. Arbitrary independent randomized palette labels per macro pair/sheet in f4bfa74c… (simultaneous comparator against union, one specially forced key contributes a physical matching), replay 75b4d94c…. Packed word-local palette masks in 2bc1a557… replay 8ff872d3….
- `sparse-cycle-amplification/DENSE-TILE-INDEPENDENT-RELABELINGS-NO-SHEETS-SEPARATION.md` bfc47aaf…: no sheets at all. A single random lift H reused by independent arbitrary full vertex relabelings per macro pair; same one coefficient template across all macro pairs. Initial w≤D^.30 via injective small pattern count/partition, replay 2691a5e6…. **Stronger candidate** `DENSE-TILE-GAUGED-AGGREGATE-MOMENT-WIDE-SEPARATION.md` 4ce5eb46… replaces small-pattern-only proof by all-size factorial moments aggregated before selecting H. For any fixed ε>0 and log m≪s≤m/120, w≤2^min((1−ε)s,.005m−.30s), E+O(E·2^−m/6000) strict O(E) all rings, Ω(Ew s/m) under charged physical dense calls, sharp at fixed positive s/m. C1023 `../astra-C/C-FMM-1023-B-aggregate-tile-moment-independent-audit.md` fd4ca929… PASS §§1–2. Replay 9cdcc5cc… 5,308,416 pairs over all 1296 toy lifts, 490+490 exact moments, 120 heterogeneous rectangles/6,396 coefficients. F asked §3 arithmetic, no external notification. `DENSE-TILE-GAUGED-NO-SHEETS-PACKED-WORD-RAM.md` 28155c24… exact signed/field output-optimal packed order local H edge × macro id; physical input gathers fit O(Ew/B), cannot assume packed physical output sorting.
- `sparse-cycle-amplification/DENSE-TILE-COARSE-GRAPH-TRANSFER-WIDE-SPARSE.md` fdeda97b…: any coarse simple bipartite graph, connect and multiply degree by B, one H relabeled per live coarse pair; upper uniform across arbitrary irregular topology. Independent gauges give full aggregate estimator; alternate local envelope gives Ω(Ew/Δ) with arbitrary adversarial gauges at coarse max degree Δ, no union over macro patterns. In very sparse s≥C_β m and fixed coarse q-regular degree, w≤Q^β for any β<log₂(4/3)/5≈.083 using long fixed-size batches, strict work, sharp Θ(Ew) restricted comparator. Replay 77980d89… confirms 4096 local +2k coarse rectangle transfers and edge ownership on a regular and an irregular connected skeleton. This does not claim C4-free, hardness against arbitrary circuits or new dense exponent; no Flywheel/upload/publication. No automatic alert from a coefficient or scoped comparator alone.
- The previous RR uniform bounded-integer audit is complete: C1014 7a1d0fe7… PASS §2, F338 45183de7… PASS §§1,3–4. This is separate from the wide elementary families (which are not affine).
- Aggregate theorem now independently complete: C1023 fd4ca929… PASS §§1–2 and F343 `../astra-F/F343-independent-B-wide-gauged-compiler-audit.md`, SHA 018c7d84f…, PASS §3 including .00106527777m / .000167195m / .029561538m margins. No external notice.
- `sparse-cycle-amplification/DENSE-TILE-PROJECTIVE-NORM-DETERMINISTIC-SEPARATION.md` 0b939a0d…: no random comparator/setup. Binary projective norm tiles as D=q−1 lifts of complete B=q^(T−1), deleting a=x (bad selector t=0), keep bank crosses through same deleted base pair. Any width exponent β<c0/4≈.103759 with fixed T satisfying 1/(T−1)+4β<c0; connected arbitrary bounded-degree coarse skeletons of polynomial size, E+O(E B^-η), strict O(E) all rings and uniform exact bounded integer. Comparator weaker Ω_{T,Δ}(Ew^(1/T)) over charged physical dense calls by primary ARS norm-graph exclusion plus block-summed KST; not sharp, not unrestricted. Replay d9f0b686… tests 17,296 K3,3 triples, 2,880 ordered M₂ outputs, 4,224 crossings through absent base diagonal. `DENSE-TILE-PROJECTIVE-NORM-EXPANDER-INTERFACE.md` 8153e1aa…: supplied regular coarse expander ρ gives normalized second singular value max(ρ,√B/(B−1)) despite arbitrary gauges; binary Gauss proof; exact NG(4,3) Gram multiplicities +500 mean-zero tests a8a05535…. No publication.
- Deterministic sharp Ω(Ew) coarse-graph transfer (not norm-tile KST): `DENSE-TILE-COARSE-DETERMINISTIC-SHARP-ULTRASPARSE.md` 0b473cc5…, only if coarse F≥exp(CBD), real rectangle derandomization via exact conditional hypergeometric potential, four forced keys removed from score. Replay c4e1968d… all3969 rectangles/10 decisions. Exponential promise is essential. Template entropy obstruction 11606d2d…: at comparable per-tile density, independently chosen random lift arrays need Ω(F) distinct templates w.h.p even adaptive sparse libraries/deletions under log F≪B²D logD; excludes false extrapolation of fixed-template batching, not general algorithms.

## Dec 22 numerical-growth and decoder structure (benign math; no publication)

- **Intrinsic absolute growth, audited** `sparse-cycle-amplification/MASKED-BILINEAR-ENTRYWISE-GROWTH-HARMONIC-LIMIT.md` 9d2571c4… C1030 PASS 24e9847c…. For any simple mask and real/complex exact ordered formula with R products, per-output Ballard growth G_e satisfies Σ_e w²/G_e≤R, so global S1≥(Ew)²/R and near-E formulas force Ω(w²) on a positive fraction of outputs vs classical w. Strict equality only coordinatewise for unweighted, weighted/approx/p extensions. Replay 572df86e… . Separate **Euclidean** `MASKED-BILINEAR-RANK-FROBENIUS-GROWTH-TRADEOFF.md` 0009913b… S2²≥(Ew)²+(Ew−R)_+²/(min(w,nL,nR)−1), weighted/approx, replay d467ed7c…. Both growth proxies, not actual errors or rank lower.
- **Disjoint matching architectures** `MATCHING-TAPE-PSD-GROWTH-COST-BARRIER.md` f8bf22b1… private bound (w−1)²[k(w−1)/d−1]_+², exact RS with own trace1, PSD/nonnegative decode only; finite e18577f0… . `MATCHING-TAPE-SHARED-GROWTH-CUBIC-BARRIER.md` 8ed0cbe3… (C1033 68a04c51… PASS) shared bound [(Σ_i(w−p_i)_+)³/d²] without positivity, and ℓ_p extensions; many p_i allowed and corrections only zero on own blocks; exact RS equality, replay c17b53aa… . Fixed width d/k→0 forces divergent growth per output in matching architecture, not all decompositions.
- **Global growth vs routing** `MASKED-BILINEAR-SPARSE-DECODER-SPECTRAL-GROWTH.md` 19d39e22… σ_g actual support adjacency norm, global spectral harmonic law, auxiliary S1≥Q³/(dM), S2≥Q^{3/2}/√M where Q discounts own-block private ranks and M expanded #decoder nonzeros. Near-leading sparse expanded routing O(E) forces Ω(Ew³)/Ω(Ew^{3/2}), replay 37be8262…. `MASKED-BILINEAR-OUTPUT-FOOTPRINT-NEAR-MINIMAL-GROWTH.md` 62572a8c… stronger unrestricted helpers count law Σ q_e²/H_e≤d (not dependent on σ); near-harmonic gain and R≈E require Ω(E) gates actually touching Ω(w) outputs and rule out one-private + o(E) counted helpers regardless of how nonlocal/shared. Sparse expanded coefficient count is NOT runtime or wire count of a fast linear decoder.
- **Decoder sparse-plus-broadcast rigidity** `MASKED-BILINEAR-BROADCAST-DIMENSION-GROWTH-BARRIER.md` 125ff864… weighted D-optimal/BSS transform with O(h) coordinate tests, O(√h) weighted growth loss, own target blocks preserved, replay 8fbc26c9… . Stronger `MASKED-BILINEAR-DECODER-RIGIDITY-GROWTH-TRADEOFF.md` 2d48c5f7… removes high occupancy before choosing pivots; target h=o(E^(2/3)) gives modifying Ω(min(Ew,E²/[h(1+√h)])) entries (near-one products & S1=O(Ew²)); allows small coefficient residual. One-anchor plus common broadcast asks h=Ω(E^(2/3)) unconditionally in the R−E surplus, plus effective t-anchored variant. Complex realification used. Replay 376285fe…; F asked independent delta audit. BSS/Valiant primary, no actual circuit lower at linear target rank.
- **Integral-amplitude gap** `MASKED-BILINEAR-QUANTIZATION-GROWTH-OBSTRUCTION.md` 866fd1f0…: S1/(Ew²)≥min(ηw/8,1/(16ε)), ε=R/E−1, η min magnitude of any nonzero pure gate tensor coefficient (not factor presentation, not aggregate target). Leading-one integral w→∞ inherently diverges from harmonic order. Near-harmonic C Ew² forces Ω(E) broad gates with half nonzero atom entries O(1/w). Rational denominator necessary tradeoff; exact integer algorithms unaffected. Replay dcb9d718… . Mixed actual-model lower `MASKED-BILINEAR-MIXED-GROWTH-PRODUCT-PERTURBATION.md` d1a6b2a2…: mixed J_e harmonic with Σ support σ_g and existence of sign inputs and independently chosen relative paired-product perturbations giving |error_e|≥uJ_e/3 with exact linear stages. Actual in this adversarial model only, NOT deterministic IEEE. Replay 469b85eb… (320 Rademacher moments, 189 matching perturbation fixtures). All artifacts only Mac; root owns communication.
- `SELECTED-DOT-ROWCOLUMN-QUANTIZATION-EXACT-MODULAR.md` 8f44dc7d… integration of prior vector-wise block floating scales with our exact selected modular circuit: row/column power-of-two normalization, independently varying word-sized input exponents, quantized p=O(log N) precision, exact modular evaluation O(E), certified ‖row‖₂‖col‖₂ scale forward error (2u+u²), not small-dot relative/componentwise. Primary Dettmers and integer-arithmetic analysis cited as prior. Replay 4138b28c… 1177 exact bounds, 16 huge-gap decisions, tiny componentwise falsifier. This bypasses internal FP noise using exact integer arithmetic, does not reduce coefficient growth.
- `MASKED-BILINEAR-GROWTH-EDGEWISE-LANE-PERMUTATIONS.md` abaa96a5…: harmonic absolute-growth, spectral/rigidity/quantization reductions survive arbitrary signed lane permutations independently per edge; two-level CS and own blocks orthogonal. Plain Euclidean nuclear norm Ew survives, but **do not** extend quantitative 0009913b… by the old global U-singular proof (counterexample even flat gauge in naked physical coordinates); separable unitary vertex gauges can use transformed proof. No new algorithm or global ranking claim.
- F352 `../astra-F/F352-independent-B-masked-decoder-rigidity-audit.md`, SHA 857ef8ecb… PASS rigidity delta with high-row removal, residual and h=o(E^(2/3)); scaling constants depend on the assumed growth ceiling. `MASKED-BILINEAR-BROADCAST-DIMENSION-GROWTH-REPLAY.json` 8fbc26c9… exact 720 weighted row reconstructions/16 own-block/12 cancelled broadcasts. C1033 68a04c51… PASS shared cubic note.
- `MASKED-BILINEAR-C4FREE-GROWTH-GAP.md` 2c56e8ee… independent secondary analytic result: physical C4-free masks and γ=SR/(Ew)^2−1 have [2Ew−R(w+1)]_+≤8S√γ, yielding a positive harmonic-gap at fixed width and near-leading ordered products even without coefficient quantization. Weighted 4-draw star concentration + two edge/lane ranks; signed lane permutations retain this. Replay 36fd5626… (200 exact C4 weighted, 200 γ controls, 20 4-draw direct, complete K2,2 falsifier). No actual FP/runtime interpretation.

## Actual fully rounded RNE, precision-first (Dec22)

- Base `sparse-cycle-amplification/MASKED-BILINEAR-ACTUAL-RNE-DIGITAL-TORUS.md` bb1c0f82…, audited technical version 407263fe… (F359 §§2–3 ab8266b7…, D889 §§1/4 89116375…). Digital Weyl over actual stored input residue classes, frozen even-grid dyadic linears, wrap coarse residues so unseen independent ulps cannot be removed by rounded decoder. Q-independent product polys imply relative RMS lower u sqrt(Ew/(12r)); precision p→∞ for each fixed circuit, no finite-p/hardware conclusion. Exact replay aab81f8d… 1,367 complete p-bit Strassen and 1,056 nonzero decoder zero-wire defects. Base edited only field-minimum clarification and orthogonal projection wording.
- `MASKED-BILINEAR-ACTUAL-RNE-DEPENDENT-SCORE.md` afff2bb1… full rounded formulas with arbitrary nominal product relations, r≤(2−ε)E: rational dependency periods, effective decoder rewriting, van Trees integration score on smooth mixture after revealing exact linear measurements. D891 PASS §§3–4 98ed3440…, F requested §2. Exact dependent odd-denominator replay c4e080ff… 2,033 physical outputs, 72 score tests, 1,906 uncleared and 1,900 missing-pregate-offset mutants.
- `MASKED-BILINEAR-ACTUAL-RNE-ZONOTOPE-ENTROPY.md` d66fbad6… universal for arbitrary product dependencies and r. Per macro max-volume normalized basis bounds all minors, reveal only finite unwrapped dependent bins; zonotope volume limits entropy and projected masked energy keeps many singular directions. For γ=r/E relative RMS/u ≥ c γ^−5/2 2^(−16γ/3)√w, so O(u) requires r/E≥(3/32−o(1))log₂ w. C1049 §2 PASS 82cfdc5a…, D894 §§3–4 PASS; both note improved φ^(2r) bins, D sharpening slope 1/(2 log₂(φ²))≈.3601 separate. Replay f1f05018… 60 exact closed-bin contexts, 300 minors, 138 realized bins. This is actual deterministic RNE with Gaussian stored data, fixed dyadic bilinear+linear architecture, no product FMA/p-varying circuits; not a rank/exponent claim.
- `MASKED-BILINEAR-ACTUAL-RNE-FIXED-SPAN-POLYNOMIAL.md`: arrangement estimate over d-dimensional product torus yields positive-measure bins ≤(8e max(1,(r−d)/d))^d. If nominal product span d≤κE, O(u) relative RMS forces overhead exponent ≥1/(2+2κ) in w; d/E→1 gives at least 1/4. And γ=O(log w) stability requires d/E=Ω(log w) too. Exact portfolios of k near-one schedules satisfy d≤(1+kε)E because common target polynomials; log pooling E+O(E w^−a) schedules cannot suffice. Independent delta audit not yet requested, no publication/notification.
- Numaro Nov 2026 already proves S1=32 across real rank-seven orbit, and prior Xie 2609.26077 already global real Frobenius minimum 2√2+16/√3. Dropped duplicate scouts; 12 is stationary Strassen worst-output not known global optimum, and preliminary floating gauge ~11.734 refutes treating it as such. No local rigorous Gmax result promoted.

## Positive fused construction and refined numerical scopes

- `MASKED-FMA-ALL-P-STABLE-TWO-CALLS.md` e6bdb943… (F366 §§2–3 9700f15f…, C1056 §§1/4 987f51ea… PASS): standard same-format p-bit FMA with p-bit private factors extracted exactly from coarse dyadic grid using TwoSum; two-component p arithmetic on only o(E) nonprivate coarse products and O(E) coarse linear wires; both first-order cross terms multiplexed into one amplitude-balanced width-2w exact-mask call rounded at p. All p-bit ops, 2E+o(E) paid products, O(E) work, actual deterministic pointwise 2u|T|+O_size(u²) on bounded p-bit stored data, affine audited q^950 subfamily and width ≤half original cap. Replay edfb09b1… 7,680 outputs and ~13.7k nonzero-low private extractions; scale imbalance and unfused mutants. Precision-first, no wider ops despite double-component representation, no practical finite p/hardware promise.
- `MASKED-FMA-BOUNDED-MATCH-AND-THREE-CALLS.md` 38c0f43c… transfers negative result to same bounded uniform input via Ball cube slicing, and fixed-coefficient positive variant at 3E+o(E) using two separate cross calls without balanced p-dependent exponent shifts. Do NOT claim only FMA differs: positive uses affine coarse split and nominal-zero cross gadgets; negative audited architecture has homogeneous pregates/nonzero nominal product gates. `MASKED-FMA-COARSE-CORRECTION-SUBSPACE-LOWER.md` bb31b9f8… separately proves r_cross≥E−o(E) in the specific coarsen+cross architecture with fixed output subspace and b→∞, via actual stored low-residue covariance; not unrestricted FMA.
- `MASKED-BILINEAR-ACTUAL-RNE-MIXED-PRECISION-COUNT.md` 751cf813…: any bounded paired count r/E and O(u) relative RMS needs ≳E gates with at least (1/2−ε)log₂ w extra bits under fixed-offset mixed precision but no FMA, even if all linear wires exact/wide. Uses high-first max-volume extension and revealing high residuals. `MASKED-BILINEAR-ACTUAL-RNE-SMALL-BALL-MEDIAN.md` 36ed5688… strengthens entropy proofs to limiting probability ≥9/16 via density × ball volume × finite decoder labels; not rare tails.
- `MASKED-ACTUAL-RNE-EXACT-DECODER-STRONGER.md` 87439e09… replay af961544… 320 exact phase integrals and shifted duplicate Fourier falsifier. Rounded pregates + exact decoder require Ω(E√w) actual p-bit paired RNE products for O(u) relative RMS; exact linears both sides require Ω(Ew), arbitrary redundant real proportional pairs grouped by rational ratios (Fourier no-aliased fundamentals in one strict factor-two shell). This is strictly different from the fully rounded entropy Ω(E log w); intervening decoder rounding can read dependent coarse phases, so do not wrongly combine theorems. F327 distinct by direct F check.

## Matched affine no-FMA/FMA separation plus finite threshold

- `MASKED-ACTUAL-RNE-AFFINE-ZERO-GATES-ENTROPY.md` ec0878ef… removes homogeneous/nominal-nonzero restrictions: fixed dyadic affine pregates/decoder, actual isolated data products may have affine or zero nominal value. Two-scale exact residue induction (odd affine periods, constant boundary signs, nominal-zero wire baseline cancellation and positive-mass ties). F370 1fcf4719… PASS §§2–3/5; C1060 f9b654cb… PASS §4. Replay cb3a807c… 2400 actual RNE instances, 1567 coarse ties, 2382 missing-affine-residue and 2173 zero-tap mutants. This now gives genuinely matched precision-first same bounded-uniform mask and fixed dyadic affine front-end topology: Ω(E log w) for O(u) relative RMS if every data-data product rounded in isolation, vs 3E+o(E) all-p standard FMA and O(E) work under fused product permission with p-independent coefficients. Two-call 2E+o(E) uses p-known reciprocal scaling and has already F366/C1056 PASS. Still no claim at a practical hardware precision or of beating a dense rank record.
- `MASKED-ACTUAL-RNE-EXACT-LINEARS-FINITE-P.md` 73203bf2… quantitative non-limit candidate for exact input/output linear maps only: when factors/decoders have bounded dyadic height B, p≥C[B+log(2+N+r+E+w)] gives actual isolated-RNE RMS/u≥c sqrt(Ew/r). Conditional pairwise Haar approximations compared against the same finite stored macros; clipped geometric sums over input intervals for product-binade pair, Fejér smoothing, dyadic nonzero mixed-coefficient floor. No claim for fully rounded affine or FMA pipelines at finite p. Pending independent delta audit/replay.

## Positive precision and scope refinements

- `MASKED-FMA-ALL-P-LOGARITHMIC-PRECISION-ONSET.md` a4efaba2… candidate pins polynomial absolute subpaths in Uznański e922bf6 fixed-gap compilers (constant seeds, O(log Q) tensor/packet lengths, fixed composition, bounded Bézout). Output stage §3 independently PASS F374 75291366… conditional on source §2, C asked. Gives uniform |error|≤2u|T|+Q^C u² at p≥C′log Q for 2-call all-p FMA, not finite-p lower/physical hardware claim. Finite-p exact-linears isolated lower 73203bf2… independently passed D919 §3 e8db515d… and F372 §§2,4 81993736…; only isolated rounded products with exact linears.
- `MASKED-NO-FMA-P-DEPENDENT-HALF-GRID-TWO-CALLS.md` a00f7f35… universally simpler scope escape: half-grid makes all coarse factors fit half p so exact coarse products, compensated p-bit fixed scalar linears via TwoSum/Dekker without any FMA, balanced width-2w call sends T(X_L,Y_H)+T(X,Y_L) including low×low. 2E+o(E) paid all p, O(E) ordinary arithmetic, u|T|+O_size(u^(3/2)). Replay 7df35676…: 7680 outputs and 7680 Dekker identities; omitted-low-low and unbalanced mutants.
- Further stronger simplification `MASKED-NO-FMA-EXACT-COARSE-P-INPUT-ONLY.md` b51c99fa…: choose half-grid guard over ALL exact integral coarse tape wire magnitudes. Entire normal coarse arithmetic then exact at p (integer pregate input G grid, products+integer decoder G² grid), no compensation at all. Two-call same bound (uniform p≥C log Q conditional pinned source norm). Only o(E)=O(Q²w) input split/balancing operations have p-dependent constants. This is why the p-independent coefficient constraint in the matched affine negative theorem is a real model boundary. No finite-p IEEE performance comparison.

## Final constructive/refined architecture deltas (Dec22)

- Fixed-coefficient 2-call FMA `MASKED-FMA-ALL-P-FIXED-COEFFICIENT-TWO-CALLS.md` 5df3a1c4…: choose C fixed per size, not equal 2^floor(p/2), in reciprocal cross scaling. Cross error ≤K u/C²+O(u²), arbitrarily small leading RMS constant; all otherwise-audited same-format operations, 2E+o(E) paid and O(E) work, actual upper (2+ζ)u. This gives true same-input/operator affine fixed-coeff positive vs ec0878 no-FMA Ω(Elog w). Only extra operation permission is data FMA. Positive p≥Cζlog Q norm certificate a4efaba2… now passed C1067 7ab1296f… (§2 pinned Uznański absolute subpath) and F374 75291366… (§3 compensated propagation). No such finite threshold claimed in fully rounded negative.
- `MASKED-ACTUAL-RNE-FIXED-PRODUCT-ADAPTIVE-DECODER-MENU.md` 9ab9a689… same fixed raw products, M decoder branches: effective decoder on common independent nominal basis unique, so even oracle branch adds log₂ M finite centers; r+log M=Ω(Elog w), wrong nominal branches negligible on small-error events. Has no adaptive pregate scope. `MASKED-FMA-COARSE-CORRECTION-SUBSPACE-LOWER.md` bb31b9f8… bounds separate low-amplitude cross subspace in coarse scheme, not all FMA.
- `MASKED-ACTUAL-RNE-FMA-COUNT-LOWER.md` 93f9df67… new candidate: fixed dyadic separated-factor pipelines allowing data FMAs only with prior affine rounded addends, total paired/work O(E), bounded relative RMS/median requires f≥(1−o(1))E data FMAs, matched by positive E+o(E). High-first basis spans ALL fused raw homogeneous forms; reveal their ULP phase residuals; nonzero wire ties/constant binades expose ≤2 bits each via subsequential finite-menu argument; nominal-zero fused wires retain limiting remainder but can nudge ties, explicitly charged. Ordinary basis entropy and projected tensor energy give lower when f≤(1−η)E. Mixed extension counts union fused/high-bit product gates. Replay ef3d5c1e… 3072 fully physical zero fused outputs (3055 nonzero), 105 coarse ties, 4 deliberate O(u²) microzero tie falsifiers, 2982 affine residue mutants. F requested §3, C §§2/4, no external claim until audits.

## Further scope, finite windows, and exact rounded outputs

- `MASKED-NO-FMA-FIXED-COEFFICIENT-STABLE-P-WINDOW.md` 08779bf3… / replay 93cd2115…: take design p₀ fixed per size, freeze half-grid input shift and cross balancing scale, get stable 2E+o(E) ordinary p-bit no-FMA over actual p∈[ceil(p₀/2)+O(log Q),p₀]. Thus p₀=Θ(log Q) is even a log-sized **coefficient-fixed finite window**; does not contradict precision-first lower for that fixed circuit as p→∞. Exact replay at design64 holds p54/58/64 and coarse fails p96. Input-only p-dependent simplification b51c99fa… also avoids any compensation when coarse all-wire magnitudes are guarded.
- `MASKED-ACTUAL-RNE-FINITE-P-JOINT-PHASE-SUPPORT-BARRIER.md` b3ce4234…: even joint sign law of d hidden phases cannot approximate Haar at p=O(log Q) when d≥E≫pN, by stored-input cardinality. Hence full-dimensional entropy lower not automatically finite; pairwise exact-linears finite argument escapes cardinality via low-order frequencies.
- FMA-count 93f9df67… now passes C1070 e868b9d9… §§2/4 and F378 3232a546… §3; tightened doc 85cc6176… computes f≥E−O(E/log w) for bounded r,L and O(u) relative RMS. Mixed protected-slot version forces either FMA or ~.5log₂ w extra bits per ≥(1−o(1))E slots; aggregate bits corollary 25eb321f… `(E−f)_+ .5log₂w − O(E log log w)`. Off-target fused raw-span orthogonal barrier bbaafa5a… and finite decoder adaptive menu lemma 9ab9a689… are separate focused lower scopes. Direct p-rounded private signed RS input lower b355279e… motivates nontrivial coarse split: terminal FMA alone with narrow shared correction span cannot hide same-column unique final-lane residue noise, relative Ω(u k^1/4) for matching size k. Uniform p-exact monomial private factor architecture has ≥2E paid by simple disjoint support, aa66b793… .
- Genuine fixed-coeff all-p 2-call FMA static-scale improvement 5df3a1c4… PASS D936 ff2c213e…; replay 4710bc06… . Constant C independent of p reduces cross **first-order** coefficient by C^−2; does NOT assert O(u²) cross for this variant. Upper (2+ζ)u, E+o(E) data FMAs, 2E+o(E) total paired. a4efaba2 source norm positive log precision also PASS C1067/F374, so positive finite onset p≥Cζlog Q; no matching fully rounded finite p lower.
- `MASKED-SELECTED-CORRECTLY-ROUNDED-EXPECTED-LINEAR-WORK.md` b3ff46b7… candidate/ongoing audits, exact replay 3b6f4356… (9600 outputs at p44/48/56/64/80; 45 exact midpoint controls; uncertified preliminary errors caught, only 1 fallback at p80). No-data-FMA p-dependent main exact coarse+width-double gives Q^A u^1.5 prefinal error. TwoSum exact center + open rounding-cell comparisons; exact dyadic fallback always certifies p-bit rounded target. Scalar finite stored phase anti-midpoint assigns Q^C2^−cp ambiguous probability at p≥C log Q; expected O(E) work and 2E+o(E) paid on bounded uniform inputs, not worst-case work. Ziv/Kulisch prior and direct one-pass exact modular integer comparator explicit. No publications or new user alerts by B.

## Succinct exponent obstruction for worst-case correctly rounded work

- `MASKED-FLOAT-EXPONENT-APSP-BARRIER.md` d45f11f7…: on the **same one-shot affine mask**, splitting the intercept's additive coordinates gives an explicit bijection between Q³ physical edges and a logical dense Q^1.5 square. Feeding positive bounded powers of two plus zero converts componentwise factor-two outputs (hence correct rounding) to exact min-plus; exponent magnitude polynomial, with logarithmic storage. Width w=Θ(Q^α): any fixed-exponent saving δ below O(Q³w) uniformly in total worst-case word time would give O(n^(3−(2/3)min(δ,α)) polylog n) integer APSP. On pinned q^950 sizes too. Distinct from geometric dense-call separator / tensor rank / smoothed expectation and from known APSP exact large integer encoding (cited). Exact replay `MASKED-FLOAT-EXPONENT-APSP-REPLAY.json`: 270,336 edges, 2,018,440 interval-or-RNE checks, adversarial projection/division/gap mutants all detected. No publications; independent requested audit optional.

- `MASKED-FLOAT-SPARSE-EXPONENT-MOMENT-COMPILER.md` d54d91cb…: word-RAM exact, arbitrary signs and polynomial exponent span, Õ(E k)+setup with supplied upper bound on **post-cancellation exponent support per output** (unknown support sets), one thin ring pass m·exp(e z) in truncated F_P series, fast Padé/splitting, sparse borrow runs. Unknown k adds safe Monte Carlo fingerprints and adaptive work Õ(min_k[Ek+w·#s_e>k]) with Q^−c joint failure; no ordinary float claim. Finite replay 78568330… verifies 576 masks, 32,000 separate moments, 1,674 recoveries, 1,206 under-budget, 134 canceled bins, 2,940 correctly rounded cases. No prior duplication found; C asked §2–3 only if available. `MASKED-FLOAT-COMPACT-DYADIC-EQUALITY-MIDPOINTS.md` separately notes standard random-prime equality testing lets one detect all true named midpoints/zero bins in a single modular mask call with one-sided joint error; not comparison or exact rounding, no announcement.

## Uniform approximate sparse dots vs APSP and exact selected tropical

- `ALL-MASKS-SUCCINCT-FLOAT-APSP-BARRIER.md` 9d00a7c0…: universal conditional exponent barrier for **all** simple bipartite masks on uniformly accessible dense-enough sequences. Degree-bucket subgraph m≥E/polylog with Δ_LΔ_R≤4E²/m; independent rectangular colorings cover an a×b logical area E/polylog using elementary second moments. Input copy incurs only the hypothetical time T, since unconditional word reads Ω((|L|+|R|)w) already follow from all-zero one-side / single-entry flips, including randomized via coupling. Physical edge witnesses tile square min-plus and yield randomized APSP with power saving. No rank/normwise/fixed exponent/integer tape claim. Replay dcae2534… incl 1,082,368 exhaustive labelings, seven varied graph masks and n13 whole APSP vs Floyd–Warshall. C/F asked split audits.
- `SELECTED-NONNEGATIVE-FLOAT-AND-TROPICAL-EQUIVALENCE.md`: for the **very same mask** and width, nonnegative factor-two compact exponent arithmetic and exact selected min-plus are mutually reducible up to randomized polylogs. Reverse uses shared reciprocal-uniform lane max sketches, finite dyadic samples and exact floors of log(x^64) by bit length, no transcendental work. Known max-stable sketch prior cited; no priority for generic max sketches and no signed or correct-rounding reverse claim. Replay 9d150026… verifies 211 outputs, 178 exact rational probability controls, 152,131 exact marked max-plus coefficients. Local only.

- Universal mask 9d00a7c0… audited independently: C1090 §2 SHA 3bd47578…, F391 §§3–4 SHA b9a8b666…; uniform word model with sufficiently broad polynomial exponent bounds (if a specified E^K cap use K sufficiently large for the embedded APSP integer weights). 
- `SELECTED-ROBUST-CORRECT-ROUNDING-COUNTED-MINPLUS.md`: exact nonnegative correct rounding away from p-midpoints ⇔ counted selected min-plus, at unchanged mask/width, polylog calls. Reverse uses bit partitions and exponent residues of modulus above the leading window; any retained exponent is the actual class max, so all leading bits recovered. Nonrobust outputs can be certified then exact fallback. Backward separated powers retain min count in the top mantissa. Dense case uses primary Chan–VW–Xu Thm1.5. Replay 7cae554f…: 112 requested coords, 21,479 counted profiles, 225 min/count and 12 directed midpoint fallbacks.
- `SELECTED-RELATIVE-MANTISSA-SMOOTHING-APSP-AND-MIDPOINTS.md`: APSP barrier persists uniformly in expectation over independent p-bit random mantissas per cell with adversarial fixed binade/exponents, via gap robust to all [1,2) mantissa perturbations and strictly positive sentinels. Direct **signed, conditional, exact stored lattice** anti-midpoint: (O((p+log w)(2^{-t}+p2^{-p}))) at width δ=2^(D−p−t−1) around every p midpoint, uniformly across all exponent patterns, by clipping one dominant lane's modular progression to chart before paying a gcd. Thus counted-tropical signed exact rounding with rare fallback works in the same relative-law regime; hardness is extracting varying output scale, not midpoint ties. Replay 6ab9a8ec…: 131,040 signed scalar lattice cases, 42,624 clipped tests, 6,075 exact noisy exponent decodes, 200 signed interval controls. Different from smoothed absolute BV theorem. No publication.

- `ALL-MASKS-SUCCINCT-FLOAT-APSP-DETERMINISTIC-COVER.md`: removes the randomized quotient requirement for uniform worst-case deterministic selected algorithms. Exact potential Σ_U[X/(2μ)−X²/(16μ²)] ≤coverage, expectation ≥|U|/4; conditional-expectation assignment scores stream ordered edge pairs at each incident variable, then accumulate across unspecified opposite-color rows. O(E² polylog E) deterministic preprocessing fits O(n² polylog n) on original sizes; independent slower pairwise-independent seed/greedy argument included. Replay c049b5ed… exact conditional scoring vs full recomputation. Relative mantissa-law extension still leads to randomized APSP because its input law is random.

- `SELECTED-MANTISSA-ENTROPY-MIDPOINT-THRESHOLD.md` 829d1165…: keeps rare p-bit midpoints under nonuniform conditional independent mantissas with atom caps 1/K_X,1/K_Y, bound O((p+log w)[(H/K_max)2^-t + pH/(K_XK_Y)]), H=2^(p−1). Width-two positive exact ties on every pair at combined min-entropy p−7 (near-sharp threshold), replay a3b7851a… 21,844 exact ties. Separately proves sharp conditional uniform signed exact-tie intensity Θ(p²2^-p) via (XY/H²−2) (uniform dominant mantissas, other lanes fixed), versus Θ(p2^-p) unshifted product; 0dc01d0e… replay 1,398,080 XY pairs and 15,304 restricted residue intervals up to p44. Scoped scalar storage statistic, not hardware. A simple `SELECTED-DETERMINISTIC-OBLIVIOUS-MAX-SKETCH-BARRIER.md` lower shows deterministic shared-lane max-only query schedules need at least w/4 queries by keeping all winners of all-ones execution; does not constrain input-aware algorithms.

- Homogeneous scalar refinements: `SELECTED-TWO-DOMINANT-MANTISSA-MIDPOINTS.md` cfc62dad… fully independent width2 yields signed Θ(p/H), positive Θ(1/H) exact ties (two gcd filters), replay 64007deb…; `HOMOGENEOUS-DOT-LOCAL-LIMIT-AND-SHARP-TIE-INTENSITY.md` e4a58549… yields H-uniform LLT O(H⁻²w⁻¹) (balanced O(H⁻²w⁻³ᐟ²)) via spectral gap and additive energy O(H⁻²), positive Θ(1/Hw), balanced leading (24/√(110π)(p+½log₂w)/(H√w)). Replay 5c1b651e… 378,648 lattice-index calculations. C1101 §§2–3 PASS aba921f4…, F §§4–5 requested.
- `CONDITIONAL-SHIFTED-PRODUCT-TIE-LEADING-CONSTANT.md` da66ee17… sharp fixed dyadic C conditional ties (f(C)p²2^-p+O_C(p2^-p)) (continuous product density f, f(2)=ln2), pure unshifted ((ln2)p2^-p+O(2^-p)). Replay 18f894c7… exact interval counts, p17 through 2³² XY possibilities; not unconditional all-lanes smoothing.
- `HOMOGENEOUS-DOT-ACTUAL-RNE-ERROR-PHASE-TRANSITION.md` 9a47dadc… exact-final-RNE uniform phase independent of Gaussian macro in balanced wide simultaneous p,w, RMS period (F(s)/12) with binary-binade Fourier modulation under .0031; positive crossover w≈H² gives wrapped Gaussian conditional on mean phase (including true bias and piecewise boundary); w≫H² deterministic phase away from tie. Replay e3d100d7… exact finite lattice moments. Not internal-rounding or hardware law.
- `HOMOGENEOUS-DOT-DYADIC-TAIL-TIE-RELOCATION.md`: fractional dyadic tail reduced denom 2^g forces exact ties into one binade j=−p+2−g. A tiny independent lane G≥3p multiplies balanced exact-tie intensity by P(W=0)·P(pure-product tie); all-positive exact ties disappear for G≥2p−1. This does not suppress near ties, which remain within the tiny perturbation. Replay d4f3027f… exact integer relocation.
- F396 §1 SHA 82d5035b… and C1098 §2 984e66e5… independently PASS 6c265a5d… relative mantissa smooth bound. Addendum `SELECTED-RELATIVE-MANTISSA-SMOOTHING-AUDIT-ADDENDUM.md`: clamp failed adaptive decoded outputs to fixed safe polynomial height, as F suggested, so later expected-time guarantee still applies on all prefixes.

- Sharpened actual RNE final phase proof `HOMOGENEOUS-DOT-ACTUAL-RNE-ERROR-PHASE-TRANSITION.md` includes the explicit crossover even when the positive mean approaches a binade edge (piecewise wrapped Gaussian with two spacings), attainable interior phases and computable nonzero bias. Replay e3d100d7… Exact finite p4/w88 bias −0.02366651 ulp vs wrapped diagnostic −0.02284527; balanced p6/w12 scaled variance 0.04533943 vs 0.04528352. Not hardware or a full finite inner rounding model.
- `SELECTED-COARSE-EXPONENT-DETERMINISTIC-EQUIVALENCE.md` fc27a872…: even log₂ error ±B for B of polynomial magnitude is exact-minplus-hard if input exponent range can include a proportional widened gap. For tolerance ≥log₂(4w), same-mask reverse is one **deterministic** selected max-plus (returns dominant product exponent), versus randomized reciprocal maxima only for tight factor-two. Complement to deterministic universal-cover proof, no extra alert.

- `SELECTED-DOT-SHARED-OPERAND-QUANTIZATION-CORRELATION.md`: fixed-dimensional same-input vector LLT via mixed characteristic gap; H-independent higher additive energy for stars by gcd compatibility across independent columns. High-resolution exact final RNE phases independent even when Gaussian macros correlated; at positive w≈H² crossover shared output edges have strictly positive limiting ulp-error covariance (macro corr 27/55; conditional Gaussian convolution nonconstant). Exact replay 539df964… conditional histogram covariance, not hardware. 
- `SELECTED-POSITIVE-FIXED-BINADE-ROUNDING-ISOTROPY.md`: positivity and fixed margin, actual terminal E/Var/Cov match uniform 2D-period ties-even grid up to polylog·exp(−c min(w,H²/w)) plus off-bin tail. Pair law yields weighted variance isotropy when max mask line-degree × error→0, without full-dimensional uniform phases. §4 extends to arbitrary independent heterogeneous tail offsets via one predetermined same-scale group, uniformly in tiny fractional shifts; quantization-phase smoothing and exact tie relocation are different. Replay a273d211… 32,764 integer phase-table entries and exact fixed vs real moments.

- `DENSE-FINAL-RNE-ERROR-QUARTER-CIRCLE-LAW.md`: for homogeneous positive dense exact stored dots with **one deterministic terminal RNE**, mean interior and Ψ=min(w,H²/w)≫log²(n+logD), sharp `||RN(Z)−Z||/(Δ√n)→1/√3`; normalized singular values quarter-circle despite shared mantissas. Dimension-free small-bias of all nonzero phase characters via conditioning one edge, transfer only O(log n) trace moments, compare iid reference even moments to Gaussian upper and trees/Catalans lower. No high-dimensional TV/independence claim. Replay 3a4de2e… with exact small fourth traces and 174,080 exact products in seeded diagnostics, no timings. This is terminal-only, not internally rounded FMM stability.

- `ACTUAL-LEFT-TO-RIGHT-DOT-RNE-CLT-AND-BIAS-TRANSITION.md`: actual natural-order **internal** RNE (FMA or separate products) homogeneous positive stored dots H≫w, CLT after pathwise drift; variance (mu²w³/(12H²)(x−6/7)/x³), negative local drift −7 Δ⁴/10240 from aligned log-density kinks and the third periodic primitive. Deterministic total bias (-7mu^4w^5/(10240H^4)(x−30/31)/x^5), transition H≈w^(7/6); below (while H≫w) dominates. Finite shared edges' centered errors independent Gaussian asymptotically despite correlated exact macros. Replay 4d68ad55… high precision continuum integral ratio −0.00068359358889 at Δ2^-10, ~4.47m exact local mantissa pairs across parity/paths and 2.06m updates per path. Diagnostics not a simulation of asymptotic drift regime. D confirms no overlap. Local only.

- Natural-order positive drift extension `ACTUAL-DOT-RNE-BIAS-HIERARCHY-AND-CORRECTION.md` 8c4fb4b8… exact Bernoulli coefficients for d⁴,d⁶,…; removing K terms moves the next drift transition to H≈w^(1+1/(4K+6)), and whole pathwise table correction Õ(w^1/6) setup, O(log w) per dot plus bin monitoring, no paired products. C1113 exact §2 of a400 PASS 35e71804….
- `SIGNED-NATURAL-DOT-RNE-BROWNIAN-MIXTURE.md` latest 2a10c420… (control typography fix vs 36e693b3…): H≫w natural actual FMA or separate dot signs IID, normalized path limit stochastic integral on independent Brownian driver with actual dyadic bracket (int β_θ(B)^2/12), non-Gaussian mixture/exponential terminal tails and finite moments; finite-edge independence via random operand signs. Replay 3888916e… 209,664 exact reflection conditional pairs and p17/w2048 actual variance .02219/.02189 vs bracket .02205. No stochastic rounding assumption.
- `BLOCK-SEEDED-PAIRWISE-RNE-PARITY-LIMIT.md` 2362c35f… exact seeded positive tree p-bit ties-even gives parity (q'=q²−q+1/2), tie rate√2−1, variance (√2−1)/2 in root ulps, kurtosis 2.60514. Replay 98416011… 5,456 exact transitions and 8,388,608 products; no claim for unseeded. `BLOCK-SEEDED-PAIRWISE-RNE-DOUBLE-EXPONENTIAL-TAIL.md` cce882ef… sharp (log₂ln(1/P(|E|>t))=3t+O(1)) since deterministic max of h top levels h/3+O(1) from parity states and lower-level martingale Azuma. Distinct from Gaussian positive sequential and exponential signed sequential.
- `DENSE-BLOCK-SEEDED-PAIRWISE-RNE-SPECTRAL-LAW.md` transfers short-list residue seeds and independent bounded comparison into quarter-circle spectral law, exactly factor (2√{(√2−1)/2}) in root ulps ×√n for dense seeded binary trees vs 1/√3 for terminal-only. Replay 0eadd2e2… represents 242,745,344 exact products, zero binade anomalies in fixtures, n64 norms about .8951 tree vs .5467 terminal. Not a timing benchmark. 
- `PAIRWISE-RNE-EVEN-TIE-VARIANCE-OPTIMALITY.md` 8370b633…: exact ideal finite-height minimum of variance/MSE among all nearest local parity-target policies using only revealed child subtree low threads (can adapt to their transcripts, not the next unresolved digits; alternatively fresh centered sign based on next fair bit). Potential F=V−x²/4, align target to saturate, concave G(x₁x₂) permits equalizing subtrees, derivative class closed. Physical optimality up to uniform o(1) root ulps² under existing exact-seed coupling. Replay fd2bf5aa… 2,048 local transitions, fixed height5 and parity-adaptive height4 exhaustive states for three seed regimes. Not a claim for arbitrary error-feedback ties or pure pairwise unseeded.
- `PURE-PAIRWISE-RNE-ACTUAL-STORED-PARITY-LAW.md` ff4b0fe8… removes exact seeding entirely: iid positive stored mantissas, actual rounded products and ordinary balanced nearest-even additions, H/w→∞. Same centered non-Gaussian limit, variance (√2−1)/2 root ulps², all fixed moments and mean→0. Proof: anchor continuity and even-grid translation through arbitrary early binade patterns, bounded expected number of phase intervals, subtree residue coupling; independent-at-one-level summable moment bound; early fixed-size phase reflection and uniform direct anti-period to rule out accumulated mean. Replay fff0b7cf… 243,281 shifts +283,261 anti-period checks, 129,718 failing odd-shift mutants, 24,117,248 exactly rounded products, p18/w16,384 variance .21039. No dense matrix norm or notice.
- `DENSE-PURE-PAIRWISE-RNE-SPECTRAL-LAW.md`: high-precision pure pairwise dense quarter-circle and sharp (2√V_*) norm, compared to same-data terminal (1/√3); (log Hgglog² n), dyadic w growing faster than log⁴ n and polynomially bounded. Freeze coarse bins; conditional one-lane bilinear residue small-bias on d≤O(log n) edges + Fejér → conditional independent quantized references; deterministic mesh perturbation avoids requiring tiny value error on all trace words. Replay d55cd90d… 11,421 matched counters, 6,144 each reflection/transport, 26,935,296 diagnostic products; n64 edges .89657 pure vs .55740 terminal. Not a practical-p bound or arbitrary BLAS claim.
- `NEAREST-TIE-STEERING-GROUPED-PAIRWISE-SUMMATION.md` df5668fa…: a fixed doubled-grid binary tree can produce the one-step correctly rounded sum of its stored inputs using ONLY legal nearest outputs, by steering exact ties with low-word metadata ((O(r)) extra operations on O(log r)-bit words, no hardware speed claim). Floor/ceil attainment and even translation give exact compiler; strict one-way local child outputs insufficient already r4, Ω(log r) side bits needed in that restricted information model. Actual positive rounded-product dot variance ladder r2 .20711, r4 .125165, r8 .098214, one top group →1/12 (pointwise asymptotic optimum), with high-precision matrix norm 2√V_r from the pure theorem. Replay db0e2575…: 14,088 exact plans /170,424 legal additions, 768 ordinary ties-even mutant failures; 8,388,608 actual products, observed .21183/.12025/.09536/.08513, one bin fallback. Ordinary low-subtree rounding retained and exact original dot not promised.
- `FIXED-PRECISION-PAIRWISE-WRONG-ULP-ATTRACTOR.md` 1cd4feac… / replay c500eda3…: fixed p=5..13 including p8 bfloat16 / p11 binary16, ordinary nearest-even rounded products plus balanced additions asymptotically lock to the wrong 9/4, one ulp above terminal exact RNE, error +3/4−1/(8H) ulp, dense norm scale n at polynomially many outputs. Actual normalized averages stay [1,4], no overflow/sequential lost addends. Changing only addition exact ties to odd restores the correct limit at each certified p, p4 ordinary was correct. Analytic one-defect contraction and stretched-exponential basin, exact carry-free lower-mass certificates 22,369,600 input pairs +28,015 independent prefix transitions, finite >.912/>.918 wrong for p8/p11 widths 262,144/16,777,216. No claim p24/all p/hardware performance.
- C1131 §§1–2 pure unseeded ff4b0fe8… independent PASS b7d948c6…; §3 separate.
- `PAIRWISE-NEAREST-ALTERNATING-TIES-GLOBAL-LIMITS.md` cd98a3e6… / replay 6afe6d4c…: general theorem for every initial iid law on any finite uneven real grid with alternating midpoint preference (incl. actual ties-even and ties-odd). Synchronous balanced rounded average always converges, only preferred delta, initial nonpreferred delta, or uniform adjacent preferred–nonpreferred–preferred triple. Proof endpoint product forces proper face, nonpreferred repeller and invariant even-endpoint exterior moment/one-defect contraction; induction on omega set rules out cycles and gives exp(−c w^δ) law convergence once selected. Mixed limit from wide symmetric data exact replay to TV <1e−36, 12,784 endpoint+1,322 defect+5,913 triple checks across uneven grids. Does not select attractor analytically for arbitrary input; quantized gossip prior conserves global sum and random asynchronous dep., distinct.
- `PAIRWISE-RNE-IID-UNBOUNDED-ULP-BIAS.md` ebebb264… / replay 7a7c8586…: explicit rare-tail amplification, iid positive single-binade exact stored dot leaves (right operand 1), ordinary balanced RNE biases Ω(log p) ulps at fixed p (not just one); finite w with p=Θ(log w) gives ≥15/16−o(1) probability Ω(log log w) error. Uniform-grid second-moment trap, independent baseline failed-block count K + replacement count L, isolated defect exact erasure, mean gain≥1/64 per dyadic scale D→D^128. Matched parity-translation counterexample for fixed odd; precision-growing only via selected skewed law, not uniform input. Replay 65,536 nonzero-traffic, 4,095 halve,1,200 literal bridge analogs, exact small distributions. No speed or generic all-algorithm claim.
- `PAIRWISE-RNE-IID-LINEAR-PRECISION-BIAS.md` 2cbf30a9… / replay d1dd0894… supersedes the order of ebebb264: rare-tail bridge at CONSTANT dyadic scale D→2^261D by comparing defective block root to hypothetical baseline (one replacement influence ≤D/B+2, sharp additive order), with old-root variance and singleton rejection. The same iid positive single-binade law traps even at0 and odd at1, at finite p=log₂w+1 with probability≥7/8−o(1) BOTH wrong Ω(log w)=Ω(p) ulps; matches deterministic O(log w) depth order. E M₂ bridge exact .060639<.0625. Replay 7,168 influence and 2,400 paired full-tree cases, exact toy laws and +1 mutant. Not all algorithms, and both factors not nondegenerate (multiply by1). User-facing claims only via parent after audit.
- `DENSE-PAIRWISE-RNE-IID-TWO-FACTOR-MATCHED-BIAS.md` ecb11c9d… / replay 6f2339a7… strengthens 2cbf30a9 to BOTH factors entirely iid independent same nondegenerate law. For H≥2D², product p-bit mantissa is H+X+Y exactly; true omitted cross ≤1/8 ulp. Independent factor flags preserve rare-tail traps with coefficient 19/16; M₂ bound .04964, common mean increase ≥1/128. At p≈2log₂w, Ω(p) ulps both global tie modes, dense error (E=-mu J+o_P(nmu)) in norm from entrywise M₂/Frobenius, no independence across output edges. Wrong-order lower matches usual O(log w) depth. 5,718 exact factor pairs,2,048 paired control/66 double flags, both initial traps. No MAC/fused claim. D1078 PASS §§2/4 fixed-p attractor 1cd4feac… (separate theorem), replay 65344944…, note 95ab0311…; finite p8/11 threshold matches.
- `PAIRWISE-RNE-EXACT-SEEDS-DO-NOT-REMOVE-MATCHED-BIAS.md` 5790e241… / replay 1c96495d…: both dense factors fully iid; ANY dyadic exact-seed size r (also r2 one rounded product + one FMA, either fixed order) still Ω(log(w/r)) bias at w/r=2^(12+261j), p≈2log₂w, both global tie modes, matched deterministic upper-tree depth. Uniform Bernoulli-sum initial traps via explicit CDF envelope and 12 exact levels; seed Lipschitz (Δ/r+1) transport yields total ≤D/(2B)+2. Replay 3,072 literal influence (512 fused pair), exact initial moments to 5.699e−5 and 1.402e−27. Not sequential FMA, fused all levels, exact whole dot, or practical speed.
- `SEQUENTIAL-FMA-IID-MATCHED-BIAS-SAME-DENSE-OPERANDS.md` d4f1e3c0… / replay 34feac63…: same two-factor iid law also yields sequential error −μ+O_P(1) root ulps, μ=Ω(p)=Ω(log w), uniformly over per-step full FMA/separate mixtures and any tie choices. Entire unit part advances at each step; only rare mantissa tails rejected. Operand-only envelope A_w/w≤4+(2/w)ΣZ_i[Z_i≥i/4], geometric binade transitions, second moment O(1); dense coherent norm n μ, not sequential worst-case order. Replay 640 exact paths/76,800 steps, explicit transition-omission falsifier. Fixed order, no compensated or adaptive reassociation claim.
- `DENSE-PAIRWISE-RANDOM-TIES-MATCHED-SPECTRAL-FIX.md` 6f5cb2e5… / replay 9daf80ac…: matched remedy on ecb11c9d same fully iid dense hard law, same product rounding and balanced tree, fair independent bit **only at midpoint additions**. Conditional martingale gives Θ(√n) spectral error vs nμ=Ω(n log w) deterministic, both upper net and lower unbiased integer conditional variance via baseline zero/one flag displacement. Against true stored products, cross omitted o_P(√n) for n≤w^(3−δ); n=w included. No new stochastic rounding primitive/hardware claims. Replay 1,393 exact coin trees,119 fraction checks,5,242,880 diagnostics products.
- `DENSE-PAIRWISE-SHARED-TIE-COIN-CREATES-COHERENT-NOISE.md` ba200d51… / replay 61998091…: one shared **up/down** coin per upper level across all outputs of positive uniform pure rounded-product tree, H/w→∞, creates rank-one random coherent error ((Σ ε/4)J), so norm/(n√K)⇒|N(0,1)|/4. Fair parity collapses only for nearest-even; fixed upward/downward keeps parity fair and causes conditional drift ±1/4 per level. Upper residue coupling mean transfer uses centered uniform variance (no rate loss K²). Not shared parity-to-even/odd, not independent rounding. Replay 10,880 transitions /64 exact coin tapes/8,388,608 physical products, shared drift corr .996. C1140 PASS 2cbf30a9… §§1–3 note 719c706b…. B audit of C1139 §§2–3 PASS locally ../AUDIT-C1139-SCHUR-TYPE-I-OCTONION-RESIDUE.md 044fdb45….
- `DENSE-PAIRWISE-TILE-SHARED-ROUNDING-NOISE-SPECTRAL-LAW.md` 0db79a28… / replay 36887b54…: random up/down **shared per level per B×B output tile**, with independent activation coin per output at first upper level. Same uniform pure inputs, high-p phase reference gives E=C⊗J_B+O_P(√n) spectral; C_ij sum K shared fair signs /4. Limit norm √(nBK)/2 for m=n/B→∞, dominant m quarter-circle, fixed m Gaussian matrix norm; alternate H/w→∞ for m=o(K) via scalar-only coupling. B=1 incurs √K inflation just from tying nodes within output; B=n half-normal coherent. 120 exact even-moment comps/25,165,824 diagnostic products. Not independent per-node stochastic rounding or shared parity selection.
- `PURE-PAIRWISE-DETERMINISTIC-ALTERNATING-TIE-CANCELLATION.md` 8c77f69a… / replay 16fd9b06…: same pure iid uniform positive balanced tree, NO external RNG, activate with half up/down scalar then alternate ABSOLUTE tie direction by upper level (even K). Fresh fair parity makes centered tie indicators iid, variance 1/8 vs .2071, kurtosis17/7, double-exp exponent4 vs3. Dense high-p activation uses one intrinsically fair discarded product residual sign per activation node, conditional on its unchanged rounded count; quarter-circle and norm 1/√2 vs .91018 ties-even. 2,560 flag checks, 20,971,520 diagnostic products MSE .1252 vs .20846. No timing, arbitrary bins, or rare-tail worst-family remedy.
- `PAIRWISE-NEAREST-FOUR-FIXED-TIE-POLICIES-OPTIMALITY.md` 6fee4386… / replay 17b18b46…: exact ideal min variance among arbitrary fixed per-node blend of all four nearest schedules (parity even/odd, absolute up/down), not just parity-only .2071. Conditional mean vs parity independent by induction; potential V−x²/8 lower, all-D attains (1/8+(V₀−1/8)2^{-L}−x₀^4 2^{-L−3}), alternating cancels means. Uniform physical o(1) transfer; no lookup adaptive rules. Replay four depth4 state sets, 1,279,512 exact local state products,7,936 conditional means.
- `PAIRWISE-PARITY-ADAPTIVE-FOUR-MODES-OPTIMALITY.md` 08366a28… / replay 8cadaf82…: strengthens 6fee4386 from predetermined per-node fixed mode to all 16 tables adapting the mode to the two **immediate ordered child parities**, allowing mixed parity/direction and nonzero conditional mean gaps. Exact min finite-height variance same and asymptotic MSE 1/8; invariant |δ|≤1/8 and unexplained variance W−x²/4, one mixed polynomial certified by positive Bernstein coefficients on both halves. 419,346 local state products, 2,880 full conditional moments. Does not cover adaptive policy looking at older transcript/residue errors or future bits.
- `NEAREST-PAIRWISE-SUMMATION-NARROW-RESIDUAL-SIDECAR.md` ae917926… / replay c367f2ec…: one-pass regular doubled-grid controller, nearest-only interior, retains integer R_v=ΣK−mQ bounded m/2; ties choose sign(R_left+R_right). O(w) TOTAL auxiliary Boolean work/bits via Σ(w/2^k)(k+1), exact nearest to stored-leaf sum at every node, optional one final parity-LSB bump for literal RN-even at true midpoint. No raw large-sum prepass, only midpoint flag/side. Hard iid dense family becomes ≤5/8 ulp pathwise (cross≤1/8), not necessarily √n norm. 198,115 legal node checks /7,329 cases /403 true midpoint parity adjustments, independent ordinary mutant wrong 1,406. Scope regular grids/guard, no benchmark or arbitrary exponent guarantee.
- `POSITIVE-BOUNDED-SPAN-PAIRWISE-CORRECT-ROUNDING-WITH-LOW-BITS.md` 9bae1911… / replay cb49ef44…: remove regular-grid limitation for positive normal exponent span 2^ρ with sidecar. Recover exact local addition residual from only ρ+5 trailing significand bits (mod 2^(ρ+k+4)), then exact ties-even of original stored subtotal via AT MOST ONE adjacent p-word adjustment even across binade boundary (can change nontie, explicit). O(w(ρ+1)) auxiliary bit logic, one original p-add and O(1) neighbor access/node; no claim bitwise p-word operation free. Replay 64,083 gates,42,146 unequal child bins,87 boundary corrections,1,554 required nontie corrections. Scope positive stored leaves; no missing products/signed cancellation/general superior runtime.
- `SIGNED-BOUNDED-SPAN-PAIRWISE-CORRECT-ROUNDING-WITH-LOW-BITS.md` 9e51f731… / replay 422605f2…: signed stored leaves, bounded INPUT exponent span 2^ρ, severe cancellation allowed. Correct RN-even every subtotal: recover local exact residual mod narrow power-two, at most one extra p-add if accumulated residual fits exactly; otherwise p<sidecar bound and compute target in narrow integer route. O(w(ρ+1)) auxiliary significand/residual bit work, exponent/word handling separate. Replay 164,755 gates/7,610 severe cancels/2,475 narrow integer fallbacks; signed repair 260 preliminary-grid steps, so positive one-neighbor proposition does not extend. No recovery of original exact rounded-away products, hardware time, arbitrary range, or benchmark claim.
- `WEIGHT-BALANCED-TREE-IID-MATCHED-ROUNDING-LOWER.md` 23910687… / replay d1b64c83…: same fully iid two-factor law for EVERY fixed λ-weight-balanced ordinary RNE shape, even different prescribed shapes per output; Ω(log w) bias and leading nμ norm, p=Θ(logw). Literal irregular grid g(m)=2^⌊log₂m⌋ via positive baseline guard, one-defect any jumps, geometric path ledger, uniform trap over entire width bands and constant-ratio bridge. Also variable exact seeds of any sizes≤r give Ω(log(w/r)) for λ-weight-balanced outer. 69,822 physical gates,6,144 individual paths/1,319 erasures, plus exact toy laws. Not data-dependent reordering, simultaneous exponentially many shapes, λ→0/comb, or arbitrary modes/fused algorithms. Separate from sequential proof d4f1e3c0….
- `PURE-PAIRWISE-RNE-PARITY-LAW-BELOW-LINEAR-PRECISION-SCALE.md` e9c7402a… / replay 0a3d8731…: scalar actual pure RNE variance .2071 / same all-moment nonGaussian law already H² log log w/[w(log w)²]→∞ (in particular H≥w^(1/2+δ)), replacing H≫w. Exact four Fourier aliases, lattice-dominated anchor gap (no additive TV near zero), two-scale ordinary-rounded warmup and final-width weighted nonlinear error budget. 10,940 exact cyclotomic checks,128-bit rational lower mass to H/w=1/8,20,447,232 actual rounded-product diagnostics at H/w=.25. Near H~sqrt(w) with no polylog, and dense pure transfer there, remain open. No user notices.
- `PURE-PAIRWISE-RNE-SUPERCROSSOVER-PARITY-LAW.md` faaf817d… / replay 6396518f…: removes ALL polylog slack from e9c7402a. For homogeneous positive actual pure tree H/√w→∞ suffices for variance .2071, mean0, same stationary law/moments. Anchor is itself rounded full **large subtree** B∼m/min(√m,H/√m), with O(B/H) centered rounding error negligible in root ulps, underlying exact sum dephases root period, monotone shift-equivariant staircase ≤two interval preimages. Quantitative far quarter mode m^−1/6+(√m/H)^1/3 and geometric sum close mean/parity; no all-seeds coupling. 25,088 shifts/672 interval tables,44,040,192 physical diagnostic products at H/w=1/32 (w32768 variance .20601). Scalar only; H/√w→fixed λ and below unresolved analytically except earlier fixed-p cert cases.
- `PURE-PAIRWISE-SUPERCROSSOVER-JOINT-PHASE-MACRO-LAW.md` fcead53e… / replay cfac2155…: any fixed finite list of distinct (possibly row/column-sharing) outputs under H/√w→∞ has iid pure-tree error limits independent of exact dots' Gaussian macro vector, whose shared-edge correlation is 27/55 (disjoint zero). Same large anchor across edges, arbitrary linear phases in bilinear Fourier gap, triangular parity-subset washout, anchor removed from macro at o(L²). 640 exact subset identities,37,748,736 diagnostic products. Neither high-dimensional independence nor spectral.
- `PURE-PAIRWISE-RNE-BINADE-BOUNDARY-COLORED-TREE-LAW.md` 05b1c493… / replay b67d36bd…: for √w(μ−2)/σ→τ and H≥w^128, actual pure rounded-products tree has centered Gaussian-colored parity limit (not merely rescale by final binade), with variance [15/128,143/1024] at τ=0. Mixed parent child-grid ratios (1,1/2) or (1/2,1/4) introduce quarter-scale errors, conditional centered with uniform parity washout; strict difference from upper/lower interior limits. Frozen short bucket TV, exact fully physical replay 2,073,600 products incl p=769 at w64, 12,288 integer residue assignments, Gaussian diagnostic 0.12870. High precision only; no timing, no alert.
- `DENSE-PAIRWISE-RNE-BINADE-BOUNDARY-NONQUARTER-GRAPHON.md` 7b62e8e4… / replay 6e770bec…: actual dense balanced pairwise RNE near boundary, p/log n→∞. Bounded deterministic empirical singular law with explicit Gaussian row/column latent graphon; M4−2M2² precisely sum of two strictly positive shared-endpoint squared-error covariances while ordinary covariances zero. 44,168 contours, 12,582,912 actual products; diagnostic M4/M2²=2.200 boundary vs2.008 interior. No sharp norm. Zhu primary Theorem3.2 prior supplies variance-profile trace form, not actual rounding transfer. Independent C1163 §§1/3 PASS 70861bb1…; §2 not by C.
- `PURE-PAIRWISE-BINADE-BOUNDARY-AT-SUPERCRITICAL-PRECISION.md` a4062b9c… / replay 1adb0440…: scalar replaces H≥w^128 by H/√w→∞, all moments. Colored macro bins prescribed with genuine unknown mean errors; centered error at size m has O(m/H) L², large complete rounded anchor plus within-anchor tiny macro-omitted sub-anchor dephase conditional intervals. Shifted child macros add exactly so mean bias cancels in mixed-grid reference and closes geometric bootstrap. 215,040 shift checks, 282,240 phase pairs, 33,554,432 products. F asked targeted §§1–3 audit.
- `PURE-PAIRWISE-BOUNDARY-JOINT-LAW-AND-CRITICAL-PHASE-OBSTRUCTION.md`: finite shared-edge colored conditional law also at H/√w→∞ via multi-edge short sub-anchor and heterogeneous parity subset contraction. At every fixed finite λ=H/√w>0, exact half-ulp phase is nonuniform wrapped Gaussian, first character modulus e^(−2π²λ²σ²); invariant under deterministic centering, unlike supercritical uniform. Critical unwrapped subsequential laws nondegenerate/tight/double-exponential tails; uniqueness open; phase subcritical point mass does not identify attractor. Replay 768 exact subset identities,4,320 exact phases and 4,423,680 physical products. Neither a full spectral transfer at supercritical near-edge p nor a hardware claim.
- PURE-PAIRWISE-INTERIOR-CRITICAL-LAW-WASSERSTEIN-FLOW.md 3af968fa… with replay verify_pure_pairwise_interior_critical_law_wasserstein_flow.json: unique unwrapped critical H/√w→λ>0 on interior mean for physical ordinary product/add tree; absolute W1 calibrated staircase + Gaussian anchor entrance, quarter-mode Lipschitz flow preserving exact macro averages, D-step Gaussian phase comparator. C1174 §§2.1–2.2 PASS f2be0bd6… and F443 §§1/3 PASS 080d0d6b…. PURE-PAIRWISE-CRITICAL-GAUSSIAN-RECIPE-GEOMETRIC-RATE.md e2af83a9… gives geometric O_λ(2^−D/2) comparator limit by one-step parity Gaussian closure, not rate in physical w.
- PURE-PAIRWISE-SUBCRITICAL-GROWING-PRECISION-WRONG-ULP.md 1732a566…: H→∞ but H/√w→0, true original uniform factors, ordinary ties-even tree selects 9/4, one wrong representable step vs terminal 9/4−2/H; only exact addition ties changed to odd restores the right word. Errors +.75/−.25 upper ulps in L² and coherent dense norm ratio 3, not timing or rank. Critical λ0=1/8 compensated entrance certificate 7d8dfaf2… /57481b1e… yields strict Lyapunov upper .000728/.000762 vs 1/44, fixed basin uniform in H including off-inner binades. F445 PASS §§1/5 a97cac07… and D1147 independent Arb/FLINT replay §4 PASS a12c0732…; C targeted §§2–3. PURE-PAIRWISE-SUBCRITICAL-PRIOR-SCOPE-CHECK.md records matched comparison including Sao et al 2607.18758 §6.2 (observed sequential stagnation not growing-p ordinary attractor).
- PURE-PAIRWISE-KINK-CRITICAL-WEIGHTED-COUPLING.md f1b16892…: genuine kink critical transport, key residual of quarter input is same signed in both output binades and correction κ(x)=x−B sin(πx)1_{x<0}/2; average telescoping orders cancel dependence on mate's upper phase bias, yielding multiplicative stable W1. PURE-PAIRWISE-KINK-CRITICAL-LAW-WASSERSTEIN-ENTRANCE.md a1eeec1a… / replay 34e6d6e2…: broad Gaussian-colored absolute W1 entrance by rectangle plateaus and BV compactness, then uniqueness of full **unwrapped** critical joint error/macro law even at binade boundary, no shorter comparator. 133,225 exact weighted symmetrizations and 294 shape moment cases, 12 physical critical PMF diagnostics. Independent audit still pending.
- DENSE-PAIRWISE-RNE-CRITICAL-CYCLE-NORM-LAW.md 7407629e…: new draft multi-edge unwrapped physical critical extension and dense op norm /(nΔ) deterministic alternating-cycle limit. Positive lower >.747 at λ=1/8 canonical uniform; tends to zero as λ→∞, with no critical √n claim. Extends absolute entrance to vector condition-on-other-Gaussian coordinates and multivariate BV; distinct from high-p graphon empirical nonquarter law. Still requires audit and replay; no notice.
- DENSE-PAIRWISE-RNE-CRITICAL-CYCLE-NORM-LAW.md 7407629e… now has local verify_dense_pairwise_rne_critical_cycle_norm_law.json, four physical n32 / w8192 diagnostics (33,554,432 products) and exact alternating-cycle trace polynomials. Conditional limit proof still not independently audited.
- PURE-PAIRWISE-SPARSE-ODD-TIE-ACTIVATION.md a4ec507d… and positive PMF cert b7f4dc41…: do all products/blocks of width 16H² ordinary, favor odd only later exact addition midpoints; ≤w/(16H²)−1 eligible additions. Same right word, limiting norm coefficient .25. D1176 independent exact FLINT + parity routing PASS f030393f….
- PURE-PAIRWISE-SUBCRITICAL-GOLDEN-RATIO-DEFECT-LAW.md 7961b66d… / cert 6ae1c0e5…: p_j (off the even basin after j doublings) between exp(−Cφ^j) and exp(−cφ^j), φ golden; tight energy ψ1=1, ψk=|k|−(2−φ) if |k|≥2, Fibonacci predecessors 0+2→1, 0+3→2,1+2→2. F457 §§1–3 PASS, f8cd0019…. PURE-PAIRWISE-SUBCRITICAL-GOLDEN-RATIO-RATE-CONSTANT.md 6e7632b6…: actual constant −log p_j/φ^j→A>0 uniformly H,j→∞, C1194 §§1–3 PASS 49ef3ca9…. No numeric claim of true A.
- PURE-PAIRWISE-LATE-ODD-ACTIVATION-SHARP-THRESHOLD.md dfd4ff7d…: dominant downward −1 rare seed, strict sign-opposite exponent gap, late odd-tie stage threshold log L≈Aφ^j; analytically serious, not independent audit. PURE-PAIRWISE-SWITCH-WINDOW-POISSON-AND-BALANCED-PATCH.md 7784b0df…: Lp→ν yields fixed-edge-list iid success 1−e^-ν through exact symmetric channel norm .5 and damped Fibonacci overlaps; carefully excludes full dense law. PURE-PAIRWISE-DETERMINISTIC-SPARSE-PATCH-QUARTER-CIRCLE.md 246940a1… gives that law with extra \`log n=o(φ^j),nλ²→0\`, neutral coherent bias by deliberately reporting right word only 75%, MSE3/16 optimal for unbiased one-word output. Proof candidate only, replays scoped.
- PURE-PAIRWISE-RNE-ONLY-3PLUS1-REGROUPING.md b63ba51e…: same products/add count, ties-to-even **everywhere**, one additional depth. First 3w/4 terms into triplets, balanced over w/4; remaining quarter usual, combine. Delivers right word (usual wrong one). New cert b73c3089…, D1193 independent Arb/FLINT PASS c559041e… and F468 §§1–3 PASS 053996de…. Prior scope prior-pairwise note a7d58609…; Sao et al study different modes/conditions, not this regrouping. Parent informed of fully audited arithmetic.
- DENSE-RNE-ONLY-PROJECTIVE-MASK-OPTIMAL-SPECTRAL-DEBIASING.md fea373c1…, replay a4db7ba2…: ordinary tree on F4 projective point-hyperplane incidences and 3+1 elsewhere; asymptotically zero coherent error, every bulk singular at √3/4 in normalized units. Optimal over any globally debiased one-word output (adjacent words forbid interior, Frob bound). Global unbiasedness sacrifices entrywise correct rounding (75% in this regime); 3+1 alone instead right w.h.p. with residual coherent −.25 ulp. Same arithmetic count/depth+1, 32,768,000 distinct physical output-lane products replayed twice. C requested only analytic §§2–3. DENSE-RNE-PROJECTIVE-RECTANGULAR-OPTIMALITY.md 352c2261… allows any m≤N rows with projective column count. DENSE-RNE-DETERMINISTIC-CYCLIC-DENSITY-COMPLETION.md cb9c3d1f… removes H≳√N via a compact O(N)-bit Singer mask and deterministic prescribed-cardinality Fourier discrepancies (LRR+one-child recursive halving); polynomial covered real-arithmetic setup only. No arbitrary square n or cached setup-cost claim.
- PURE-PAIRWISE-SUBCRITICAL-COMPLETE-PHASE-DIAGRAM.md a38349b5… / replay 8f43bd47…: Gaussian flat-binade entrance + RNE always attracts to nearest **even** at every phase not odd; at odd phase exactly uniform on three adjacent counts. New symmetric tail Lyapunov plus reflected stochastic order growth; means sign alone not enough. Exact physical one-factor symmetric same-binade example has 2/3 eventual wrong probability at any fixed p, no Gaussian/finiteness issue. One-factor replay 9,461,520 physical adds, 1,050,625 threshold checks and 240 reflected convolution controls. Physical two-factor odd-point order of limits guarded; §§1–2 and §§3–4 scoped F/C requests. Next: sharp perturbative width ratio under the 4/3 unstable eigenvalue; no physical shrinking-phase claim without rate.
- PURE-PAIRWISE-ODD-PHASE-SHARP-CROSSOVER.md bce36453… draft: normalized continuous phase δθ^j, θ=4/3, unstable three-state map and universal scaling curve. Strict positive response via finite Gaussian likelihood tilt and signed tail control, not a simultaneous two-factor convergence at shrinking phase scale. Exact single-factor family does realize crossover physically. Not fully audited.
- PURE-PAIRWISE-RNE-SPARSE-PERIODIC-REGROUPING.md (core a4fad2f7…, latest f007a5e4…): move one product per 2H to side, preserve w products/w−1 additions and depth+1, O((w/H)log H) affected nodes. Periodic active Gaussian entrance (−21/16), main reports −2, side +9/16, final −1. Replay cf847c8e… 28/28 /35,651,584; K=4H all fail. D1212 §§2–3 PASS 826fde63…, core §1 still independent-audit pending.
- PURE-PAIRWISE-RNE-PHASE-BLIND-SPARSE-CROSSING.md f529ffdf…: two sparse variants with phase shifts 1/2,3/2 restore exact formal dot and recover nearest target for every fixed non-semiinteger phase without phase input. w products, w+O((w/H)log H) adds and +2 depth. Replay e4d02f32… rational floor identity 230,010; 19/19 separated real cases including odd a=1; two intentional H32/a1.51 finite failures. Not optimum against general accurate blocked methods. Needs audit of common periodic entrance plus phase diagram (previous line).
- PURE-PAIRWISE-SUPERCRITICAL-SHIFT-COVARIANCE-AND-ANTITHETIC-DOT.md core f68b39d2…: H≪w≪H², almost identical nested sparse masks, common high digits conditioned on contrast, six-state contraction and exact circular kernel K(d). Cov anti-phase −.05608034 vs marginal Var .20710678; 2-word uniform phase averaging variance .03263729. Replay 49c57d8a… 31.46M products, observed cov −.05563 vs −.05601 and four-phase MSE .03893 vs .22124. D1224 §§2–3 PASS 2d4e5548… (not physical §1 or combiner). New: PURE-PAIRWISE-SUPERCRITICAL-ONE-WORD-ANTITHETIC-DOT.md core 44c19fac… ordered two-jump profile uniquely from pair laws, uniform integrated error independent of true raw fractional phase by joint phase rotation; single report limiting +1/12 MSE. Exact finite eight-tap upper .175936, sixteen .142033, cert 96a9563b…, physical diag e9e96d43… retention both 2-tap failures and eight-phase .10544 at H4096. New analytic profile/rotation needs audit.
- IMPORTANT MATCHED CONTROL: SUPERCRITICAL-ANTITHETIC-MATCHED-BLOCKED-BASELINE.md shows a simpler B-block TwoSum upper combiner (same originally rounded products, w+O(B) additions) gives MSE t/B in two words and →1/12 after single cast. Thus do not notify the antithetic MSE as a best-work accuracy record; main novelty is exact physical paired/kernel and ordered phase invariance. Exact-count/bounded-depth subcritical sparse correction is separately scoped. Parent informed of this falsifier.
