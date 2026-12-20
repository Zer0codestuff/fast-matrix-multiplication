# Ramo F: ripresa locale (03:46 CET)

Nessun rango48 intero trovato. Conservare separati rango48 razionale F37 e rango49 intero F21. F55/F56 sono chiusi: ≥39 addendi binari intatti esclusi in tutti e cinque i seed. F57 e F58 sono frontiere aperte.

Tutti i comandi seguenti partono da class-seeds/arbitrary-single. Nessun servizio esterno è richiesto. Prima di riavviare, verificare che lo stesso job o la stessa coppia di code non stiano già girando, per non duplicare CPU e scrivere in concorrenza. I log finali contengono summary/COMPLETE; i file .partial.log non sono certificati.

- python3 -B deep_n9_checkpoint.py: aggiorna l'unione senza doppi conteggi del taglio doppio, singolo/simultaneo e Fano già finito; rispetta la differenza tra esclusioni e esiti UNKNOWN.
- python3 -B deep_n9_fano_fast.py 137 134 153 72 283 301: coda esatta per i tipi dominanti. Riprende dal file JSON composto, senza ricalcolare i tipi presenti. Il programma corrente usa il verificatore screened (regressioni esatte sui tipi 19/48/60 e sui 36 nontrivial C3).
- python3 -B deep_n9_fano_queue.py: coda degli altri tipi di n=9, verificando i candidati nuovi anche nel Jacobiano ambiente mod4. I due gruppi di tipi non si sovrappongono. Rispetta il filtro F57 completato, scegliendo in ordine decrescente di maschere ancora vive.
- python3 -B deep_n10_checkpoint.py: intersezione delle maschere con minima unica e taglio mod4 già registrato. Le altre maschere bloccate dal taglio non si raccolgono come esclusioni totali.
- python3 -B deep_n10_fast_min.py --top 200: journal delle verifiche esatte della minima localmente (quota 0/1/2), in ordine di peso dei tipi; poi avanzare verso tutti i tipi di marginale 8. I dieci tipi senza marginale 8 richiedono quota3 per una diversa prova.
- python3 -B local_outer_mod4_obstruction.py deep_removals_AT47_n10_postcodim1_masks.txt --isotopes: riprende il filtro n10 dalle righe persistenti del journal. La lista è stata completamente contata e classificata; nessuna necessità di rifare il censimento di 741 shard.
- Se un candidato ambientale ha davvero mod4, usare il recupero intero esatto in rank48-public/residual_large_integral_lift.py (modalità ambient e verifica delle 4096 coordinate), senza chiamarlo successo prima della verifica caratteristica zero.

Il motore Fano smart usa una potatura aggiuntiva esatta nella parte a ≤4 classi attive: calcola il rango della lista dei dyad della linea già scelta; le classi aggiunte devono offrire almeno quel deficit verso il rango 10/11. Una linea con tutti e tre i punti attivi e un piano con al massimo quattro attivi permette al più un singolo bucket esterno. Con una linea con solo due punti attivi si possono invece aggiungere uno o due bucket. La potatura non assume che le decomposizioni cercate siano minime; verifica solo una condizione necessaria sull'indipendenza dei dyad richiesta dalla riduzione precendente. I conteggi dei piani visitati diminuiscono, mentre il numero di basi indipendenti e le decomposizioni devono coincidere con il motore già verificato.

F59 (chiuso fino a quota uno, quota due in fase finale): il file pair49_orbit_audit.py ha verificato che tutti gli 80 schemi ambiente della popolazione a 49 e tutti e tre gli estremi interi di D sono nella stessa orbita convenzionale, quindi bastano i tre modi del rappresentante 0. I comandi per i casi mancanti sono, per m uguale 0/1/2:
- python3 -B pair49_escape_plane.py --min-changed 6 --max-changed 49 --mode m --r3 --tag allr3_wide
- python3 -B pair49_escape_plane.py --min-changed 6 --max-changed 49 --mode m --two --tag two_active
- python3 -B pair49_escape_plane.py --min-changed 6 --max-changed 49 --mode m --r2 --tag lowrank_opposite
- python3 -B pair49_escape_lowrank_support.py (già chiuso, controlla i tre modi dei casi sottili/rook).
Ciascuna equazione è verificata nel tensore ambiente; nessun esito inesistente va trattato come negativo.

Checkpoint successivo (04:36 CET): F59 ora chiuso in quota≤2; F61 chiude
per l'intera orbita DPS201 fino a 11 rimozioni (38 fattori intatti) con
DRAT verificato. F62 in corso a 12 rimozioni: 22.180 candidati profondi
su 92.263.734.836, 16.508 esclusi da doppia proiezione e ultimo tipo
7×7×7 escluso con Koszul. Verificare lo stato della coda prima di lanciare
python3 -B pair49_n12_local_fano.py --timeout 120 (solo tipi con max8).
I 5.671 casi di questa coda non vanno conteggiati chiusi senza il journal.
C3–C5/KM47 raggio 9: censimenti separati, filtro modulo 4 diretto per C3
(nessun trasferimento orbitale supposto, perché la vecchia lista non è
chiusa sulla collezione profonda C3). F56 raggio 8 resta il bound comune.

04:43 CET: F62 raggio 12 chiuso (489 casi Fano esatti, zero timeout,
nessun residuo, verifica pair49_n12_checkpoint.py). Rimangono da
cambiare almeno 13 prodotti DPS201. In corsa il censimento di raggio 13.
Per massima marginale 9 è pronto il binario 128-bit, confrontato sul
raggio 12 e su un positivo piantato di larghezza 9. F63: C5 raggio nove
intero chiuso con 4.482 tagli mod4 più 120 esclusioni locali binarie.
C3/C4/KM47: tutti i gadget minimi unici; restano replay Fano e kernel.

05:08 CET: F64 raggio 13 DPS201 chiuso (0 residui). Prima necessita
almeno 14 cambiamenti nei prodotti binari letterali. F64 comprende
classificazione intrinseca 1.716 tipi, due coppie ottime a rank13, e
Koszul scanner C++ + Fano ristretto verificato. Il censimento a raggio
14 è partito con pair49_deep_removals_peel.run, controllato sul raggio 13
contro lo stesso insieme di 11.720 non peelable del checker Python.
C3: due orbite addizionali (8 maschere) escluse dal modulo 4 simultaneo
sui tre modi, con DRAT, oltre ai tagli F63 già descritti.

05:20 CET: C3, C5 e KM47 chiusi raggio nove (≥38 prodotti del seed),
C4/AT47 aperti. Il checker disgiunto è deep_n9_cross_checkpoint.py
(C3/C4/C5/KM47) o deep_n9_checkpoint.py (AT47). Le code riutilizzano
deep_local_fano_novel.run; su C3/KM47 hanno chiuso i casi che il
vecchio enumeratore lasciava in timeout. C5 raggio dieci: minimi
unici di tutti i 1.068 tipi, 73.422/136.206 non liftabili mod4 dal
taglio doppio, ulteriori tagli nel journal deep_n10_C5_fano.jsonl.
Non oltrepassare conversamente l'asserzione sui tipi controllati.

F65 DPS201 raggio 14: il primo snapshot di 4.183 maschere non
peelable (3.865 tipi, tutte marginale max10) è chiuso. Secondo batch
da 6.000 e pilot a marginale massima ≤9 già in lavorazione. Il
censimento completo procede con pair49_deep_removals_peel.run 14 10:
non classificare il file .partial.txt come se fosse finale. Esiste
una coda attiva che attende l'output finale e importa soltanto i
risultati pilot controllati per identità di codice di relazioni.
La variante 128 bit con filtri Koszul è verificata con pianta
positiva in coordinate 10×10; i casi a max9 richiedono l'altro
motore, SAT dedicata o ostruzione di rango più forte.

rank47_local_mod4_sat.py effettua il SAT modulo4 ambientale vero
(correzioni alte libere, con somme e prodotti esatti in Z/4), è
verificato da un controllo piantato intero nested a 49 e non è
equivalente a un certificato intero. I log UNKNOWN non costituiscono
esclusioni. Non è stato trovato nessun nuovo intero a 48.

05:35 CET: AT47 chiuso al raggio nove; tutti e cinque i centri
C3/C4/C5/KM47/AT47 richiedono almeno dieci vecchi prodotti binari
modificati per qualunque lift Z a ≤48. F66 introduce il filtro e
l'enumerazione con ancora produttiva: i tre vecchi timeout più
pesanti C5 r10 sono esclusi in ~5s/tipo, e la coda continua.
pair49_n14_checkpoint.py riconcilia cumulativamente i pilot,
ignora la riga scritta a metà e non confonde lo snapshot r14
con il censimento finito. Al checkpoint 10.227 foglie r14
provate e 37 pendenti nel secondo prefisso (prime 10.183).

05:45 CET: F65 ha il nuovo peeling con capacità individuali
e i tagli da piani dello stesso modo (SAT finito dei soli vincoli
necessari, DRAT verificato) e restano sette maschere nel prefisso
di 10.183. Il censimento totale è oltre 80%, non ancora completo.
F58 r10 AT47 ha 524 trasferimenti verificati per tipo da C5,
enuncia distintamente il taglio locale e quello ambiente.
Ricalcola C5 e AT47 in quest'ordine: deep_n10_C5_checkpoint.py;
deep_n10_cross_seed_replay.py; deep_n10_checkpoint.py.

05:55 CET. Ultimo checkpoint definitivo:
- F65 prefisso DPS201 r14 **10.183/10.183** chiuso, con prova
  DRAT del tipo 167 (span + slice + proiezioni di piani + 15.385
  doppi quozienti); al momento 11.131 foglie r14 certificate con
  il lowwide. Tutto il censimento era a oltre 610 miliardi su
  675,25 miliardi, non ancora finale. La shell differita avvia
  classificazione, trasferimenti e tagli high alla fine.
- F60 Strassen² standard (seed 7, distinto da DPS201) ha quota
  esterna ≤2 esclusa esattamente in ogni modo, trasferita dai sei
  cambi di modo con preservazione dei 49 prodotti. Il censimento
  a raggio 10 ha **zero profondi**; raggio 11: 3.822 profondi
  (420 peel a blocco singolo), 3.402 rimasti da certificare.
  Il nuovo strassen_nested_7_local_search.py lavora sugli esatti
  tipi (25 al checkpoint). Radius12 avviato soltanto come
  censimento: non chiamare definitivamente chiusi i peel 12
  prima di chiusura n11.
- F66 motore signal: produttivo con una retta che lo attraversa;
  se nessun produttivo, una retta con immagine nonzero in S/Z.
  Gira da journal su C5 r10 e AT47 r10. Il timeout AT47 3309
  è chiuso con replay signal, ~2s, 684 maschere prima dell'unione.
  Restano code dirette, anche quattro tipi AT a marginale bassa
  con CP SAT (UNKNOWN non conta). Nessun integrale48 noto.
- Censimento sperimentale pair49_low_q4_shadow.py: i conteggi
  delle ombre rank≤3/4/5 dei frame non produttivi a quota4 sono
  condizioni necessarie; nessuno dei 408 tipi bassi del pilot
  viene eliminato dai soli conteggi. Non usarlo come esclusione.

06:10 CET circa: Strassen² standard chiuso fino a 12 rimozioni
(F60/F67). 16 tipi, 3.955 non peelable, tutti chiusi. Ultimo tipo
7: 440/441 orbite duali GL4 chiuse dai piani, l'ultima con tutte
le 11.811 restrizioni a 3D. R13 nested già in scansione; per
classificarlo ci sono 432 simmetrie verificate. R14 DPS201 ha
censimento completo 166.783 non peelable; la classificazione
vera procede (nessuna pretesa di chiusura). C5 chiuso per >94%
dei profondi e AT47 >205 mila. Nuovi minimi AT47 in batch
900 con Fano successivo. Nessuna soluzione su Z a 48.

## Checkpoint ~06:44 CET

- F69 checks the nested R13 two direct-sum 8³ classes exactly (B-P-R
  Theorem 4.17 over F₂ plus independent quotient census). Open:
  types 19/96/167, at most 49 masks; low generic rules out lengths
  ≤11 (with existing lower bounds), ordinary rank12 timed out. Three
  glued-block SAT variants and exact fixed code searches continue.
- F70 closes **q≤1 for every nested Strassen² gauge over F₂** in all
  three modes, not just 265 centers. Run/replay and rigorous scope in
  `F70-universal-nested-Strassen-quota1-exclusion.md`. Audit informed.
- F71 derives exact native output capacity at dimensions 0..16,
  giving q2 k≥6 and only six profiles at the minimal k; one-leaf
  profile excluded. F72 excludes further profiles when one of the
  q2 external classes has four points, forcing an exact rank-one
  star shape on the seven omitted directions. No lift claim.
- DPS201 radius14 full census, 166,738/166,783 unpeeled masks closed,
  45 currently remaining, all shape 8³, no positives. Recompute
  `pair49_n14_checkpoint.py` after pending exact jobs. F65 has methods.
- C5 radius10 **closed** for integral schemes, full F63 ledger.
  Radius11 raw finished: 17,417,133,617 choices, 3,107,355 deep,
  in 260,979 exact verified ambient symmetry orbits; type classification
  is still running, not a radius11 exclusion. AT47 r10 partial.
- All files local. No integral rank48 found; F37 existing rational
  rank48 remains separate. Monitor current SAT logs before counting
  timeouts or merely necessary filters as exact negatives.

## Checkpoint ~07:00 CET

- F73 and F74 verified universal q=2,k=6 exclusion for (3,3,0) and
  (3,2,1) by exact all-mode incumbent geometry. With F72 only
  (2,2,2) remains for k=6; k>6 unclosed. F75 contains rigorous
  generalized support bounds and 265×3 fixed gauge replay in process.
  Never convert fixed-gauge coverage into an all-gauge claim.
- F76 C5 radius11 census completed and independently audited on 36,819
  exact orbit forms: 20,010 local types, 3,107,355 deep masks. 3,200
  large types/2,583,408 masks have exact unique minimum rank11. At
  least 12 types/788,274 also have zero concise disjoint rank12; follow
  the exact Fano journal for later counts. No complete integral r11 yet.
- Remaining nested R13 three glued types generic and specialized
  CP full-rank12 runs timed out. Fixed factor-multiset SAT via ≤4
  factor edits ran in mode 0, NO models; not a full exclusion. Parent
  knows full scoped results. DPS r14 still ~45. No rank48 over Z found.

## Checkpoint ~07:18 CET

- F77 closes all **q=2,k=6** universally over binary independently
  gauged nested Strassen², all modes replayed identically; thus q=2
  now requires ≥7 exterior dyads. F78 closes classes of size four
  or five at k=7. Remaining occupancies (3,3,1), (3,2,2).
- F79 closes (3,2,2) at k=7 if relaxed quotient rank is 2 and both
  size-two classes have rank-two differences (extend 11,232 exact
  F77 prefix frames, 69,120 compatible extensions, no ≥8 rows).
  Rank-one small-class / relaxed rank-one cases still open.
- F76 C5 r11 sixteen heaviest exact concise/disjoint negatives cover
  874,662 deep masks; rank11 unique on 3,200 types / 2,583,408 masks.
  This is partial r11 only, not a global bound.
- F74 exact rank7 inner census independently verified 36 schemes and
  overlap histogram 0:468, 2:162. DPS r14 remains at most 45 masks;
  nested r13 at most 49; timeout does not count as negative.
- No integral rank48 found; existing rational rank48 remains separate.
  No publication, all outputs saved locally.

## Checkpoint ~07:40 CET

- F82 fully excludes q≤2 for every independent binary nested Strassen²
  gauge in each pair mode (complete nine exact all-mode joins).
- F83/F84 fully exclude q=3,k≤7 for every same gauge/mode, including
  the seven singleton Fano case (rank-three profile atlas and affine
  rectangle certificate). No global F₂ lower bound or integer rank48.
- F85 begins k=8: the case of nine omitted outputs spanning dimension
  four is impossible when exterior coefficient rank is five. The rank-four
  coefficient case remains with only singleton/doubled classes; the
  dimension-five output case has eight exact threshold profiles.
- Next: use rank-two corrective incidence dimension to reduce k=8
  occupancy cases; exact selected output geometry first. R13/r14
  separate ledgers unchanged (49/45 masks left respectively).

## Checkpoint ~02:35 CET, Dec 20

- F86 exact dimension-five k8 output geometry: 95,040 nine-slot
  footprints / 498 exact orbits. Joint exact-gauge rank-two triangle
  ledger excludes two triple classes, hence occupancies (3,3,2) and
  (3,3,1,1) universally. Other dimension-five occupancies open.
- F87 closes the complete 3×3 rectangle at k8 in both possible
  exterior coefficient ranks. Hence every surviving q3,k8 candidate
  has omitted-output span five. Rank4 coefficients force extended
  Hamming/four double classes on the rectangle; exact affine and
  endpoint join rejects all 3,888 relaxed quadruples.
- No integral rank48; q≤2 and q3 k≤7 remain fully excluded only for
  the binary nested Strassen² neighborhood. Continuing rank2-assisted
  exact joins in the dimension-five cases.

## Checkpoint ~02:44 CET, Dec 20

- F88 excludes even one triple class at q3,k8 (113 exact geometry
  orbits / 20,448 relaxed footprints, no compatible rank2 triangle).
- F89 structural all-k theorem at quota3 and full coefficient rank:
  any eight omitted points in a native rectangle are impossible.
  At k8 this additionally closes 35,802 dimension-five footprints
  with a coloop (180 orbits), leaving at most 59,238 selections.
- F87 independently rechecked all 3,888 relaxed cross sums via direct
  16×16 integer bit-vectors rather than packed quotient labels.
- R14 DPS201 still 45 unresolved, zero candidates. No integer 48.

## Checkpoint ~02:47 CET, Dec 20

- F90 exact closure of all three- and four-double occupancies at q3,k8.
  Only 7 classes (one double) or 6 classes (two doubles) remain.
  Pair-line endpoints check complete for rank≥3 footprints; rank2-only
  completion in progress to cover every six-class case whose doubled
  classes sum to a present class.
- F89 structural rectangle restriction across all full exterior-rank
  q3 footprints; no integer rank48 found.
- Exact fixed-gauge rank-two-constrained SAT pilot started with no
  claim of solution/timeouts. Rank-three anchor atlas enumerates all
  9,080 normalized outer profiles, expands anchored rank3 matrices
  locally, and has been piloted on ten exact nonzero-relaxed anchors.

## Checkpoint ~02:55 CET, Dec 20

- F91 exact anchored rank2/3 bridge atlas plus both remaining joins
  are completely negative on 52 pilot geometry orbits / 10,152
  dimension-five footprints (no incomplete anchors/cases).
- First all-gauge single-double SAT closure (footprint #30) verified
  by CaDiCaL DRAT independently (s VERIFIED). SAT batches remain
  separate exact per-geometry runs; solver timeouts are not counted.
- Universal q3,k8 is not yet closed globally; no integral rank48.

## Checkpoint ~03:19 CET, Dec 20

- F95 factor-distinctness flips and F96 raw relaxed matching atlas add
  exact cuts to q3/q4 minimum footprints. F98 proves every relaxed
  fiber on the q4 affine cap has size at most two; F99 certifies a
  further 96/216 canonical gauge-triple obstruction in that rank-two
  projection sector.
- **F100 closes q4,k≤8 universally in the binary nested Strassen²
  neighborhood**: exact all-gauge native-XOR solver UNSAT with proven
  distinct-factor and ≥6 relaxed-activity cuts. Independent CaDiCaL
  plain-CNF DRAT audit running; do not claim checked proof until log.
- F97: full q3,k8 coverage 83,988/95,040 both closed after wave 3000.
  Wave 8000's additional 45/7,920 single-double footprints are closed;
  exact square join continues on the remaining subset. The last 17
  geometry representatives use complete verified anchor transports
  and exact Fano joins now running. Coverage checker records partial
  square and tail results separately. No rank48 integral candidate.

## Checkpoint ~03:31 CET, Dec 20

- **F105 closes all q3,k8 universally in the binary nested Strassen²
  neighborhood**, exactly 95,040/95,040 dimension-five footprints for
  both residua plus F87 dimension four. The extra paired-mode exchange
  is verified on all 36 gauges and all 498 exact geometry orbits.
- Combined F82/F84/F100/F105: in each mode quotient≥3 and at least
  nine exterior dyads for any binary ≤48 candidate in this entire
  nested neighborhood. F100's plain-CNF DRAT was independently checked.
- F102/F103/F104 begin k9: full rectangle excluded at quota4 with
  full exterior coefficient rank for any k, and at quota3,k9 with
  either possible coefficient rank. Ten omitted outputs of dimension
  five have only 2,592 rectangle-free selections at full rank,
  or 9,072 before additional rank-five tests.
- Next: attack quota3,k9 (first the residual dimension-five shape)
  and quota4,k9 without conflating binary certificates with rank48 Z.
  DPS201 r14 stays at 45 unresolved masks, zero known candidates.

## Checkpoint ~03:48 CET, Dec 20

- F107/F108: q3,k9 with ten omitted-output directions spanning five has four permitted occupancies and 30 augmented parity-check code orbits after full-support filter. Four exact all-gauge cells now UNSAT with independently checked DRAT, not all cells. Results and running queue in `class-seeds/arbitrary-single`. F109 derives a minimum-distance requirement for the incidence code in any minimal-exterior decomposition; for q3,k9 only 10…12 total omitted native dyads are possible.
- Full coefficient rank six requires six-dimensional ten-omission geometry. Complete geometry census and two independent orbit stitchers now underway; main next cuts: F89 no eight in a rectangle, F106 no coloop, then exact rank-two atlas, rank-three covariance profiles, and pure 54-orbit rank-three quotient-label code catalogue. Nothing is yet claimed excluded by unfinished checks.
- C5 r11 second exact 16-type pack: +150,390 masks, zero binary; 1,025,052 cumulatively across 32 exact disjoint concise tests; next 36 running. No integral rank48. Current C5 factors remain independent from rational F37 results.

## Checkpoint ~03:58 CET, Dec 20

- F110 completes q3,k9/full coefficient geometry (7,798,383 /36,955 orbits) and low-rank incidence filtering, no full exclusion. F112 gives a strong next cut: any class has ≤3 points, there are at least four classes, and a triple with further independent within-class relations can occur on only 270 physical footprint selections (three geometry orbits). Full exact SAT on the reduced triple cells is now queued.
- F111 starts q4,k9: coefficient rank five is forced, only 19 quotient-label code orbits, with at most one duplicate. First two exact duplicate-heavy cells already UNSAT; larger grid continues. No q4,k9 global conclusion.
- C5 r11 completed 68 exact disjoint concise tests covering 1,168,980 masks, zero binary candidates; +143,928 in most recent 36. No binary or integer rank48 witness from these runs.

## Checkpoint ~04:00 CET, Dec 20

- F113 universal elementary flip cuts with fixed geometry, including all 36 left/right factor inequalities on the last nine q3,k9/full-rank cases with a tripled class and six singleton classes.
- F114 **completely excludes that occupancy** by exact triple and rank-two anchored bridge enumeration: 1,944 selections finally cut; 19 anchors, all relaxed zero; actual needs independent incidence span ≥5, all 90 tested trial endpoints have span 2 or 3. No timeout or proof-incomplete search. Triple cases with fewer occupied classes remain only on the three F112 geometry orbits; now attacking them. Pair-only and deficient rank-five branches remain open.

## Checkpoint ~04:08 CET, Dec 20

- F115 narrows remaining full-rank q3,k9 triples to eight cells by excluding any occupied line through a tripled class. F116 independently closes all eight (finite endpoint join + all-gauge native XOR UNSAT). F117 closes remaining deficient-rank triple cases (324 footprints, 12 exact literal trials), via an augmented incidence code that explicitly handles corrections outside the true coefficient image. Thus q3,k9 now universally permits **only two, three, or four doubled classes and no triples**, with larger q or k still open.
- C5 r11 completed 100 exact disjoint concise tests covering 1,256,256 masks; zero binary candidates. No integer rank48 result.

## Checkpoint ~04:13 CET, Dec 20

- F118/F119 **fully exclude q3,k9 at deficient exterior coefficient rank 5**: all 47 geometry orbits /9,072 surviving ten-row footprints complete; no singleton sum of two doubled labels, then no three doubled labels in the last Fano-line occupancy. Thus a q3,k9 candidate must have full coefficient rank six. C++ exact endpoint/gauge trace checks, no budget.
- At full rank six, all triples were previously closed. Exact center sweep on the entire 792 rank-two-span=2 relevant geometry orbits now complete, zero centers; larger rank-two covariance spans and the repeated Fano-line case are the next target.

## Checkpoint ~04:25 CET, Dec 20

- F120 complete exact rank≤4 outer skyline (13 profiles with exact independent witnesses); new weight-four covariance filter removes 1,789 q3k9/full-rank and 12 q4k9 orbit/code cells.
- F121 closes all five pure-pair code cells on the first two full-rank center-positive geometries: exact center-chain join (codes 50/51), exact alternating-square graph joined with the complete central templates (code 53). Independent finite noes, no budget. The main d6 all-geometry, paired-mode-transport-reduced center/line queue continues. Its first 792 low-span direct cases were completely negative.

## Checkpoint ~04:58 CET, Dec 20

- F122–F123 add complete low-rank outer-line and triple skylines/gauge filters, not total q4,k9 closure. F124 excludes relaxed rank zero for either q3,k9 or q4,k9 minimum. F125–F126 force injectivity on the 3-dimensional cap-direction space on 9 cap-only q4,k9 geometries (1,512 footprints), projecting the 2,069,925 rank-two W* atlas and restoring literal endpoints and common full gauges. Independent Python column-basis checker passed all 216 hard buckets, 1,464 matrices, 36 shared anchors; no rank2 direction geometry remains. No integer, rational or binary48 candidate from these checks.
- SAT continuation on the cap-only cases uses `--capinjective` (F126), `--linegauges` (complete F123 file) and optionally `--capanchor` (table of all 303 literal duplicated pairs and compatible gauge masks, derived from the exact raw pair atlas). SAT unknowns remain unknown.
- Exact q3,c48/c52 follow-up now covers four-doubled occupancy with dedicated endpoint joins: code48 is one repeated Fano-line and one singleton-centered bridge with one shared doubled pair; code52 is two centers sharing their single singleton and no doubled pair. Batches log in `class-seeds/arbitrary-single/strassen_nested_quota3_nine_d6_four_double_wave_m0.log`. Results feed `...d6_global_progress.py`. The broad refined center and line waves and 50/51/53 continuations are still distinct.
- Length-preserving positive quota-one binary scan at 64 specified independently gauged nested Strassen² centers (family seed 5081) completed 278,030 eligible omission selections with no new rank49. This is a finite sampled-center census, not a universal bound and not an integer rank48 result. `strassen_nested_pair_preserve49_5081_*.json`, `pair49_escape_single_preserve49.py`.
- F127 adds exact physical orbit transport of the 303 anchors to 27 pinned branches with all gauges, only five representative geometries. Pinned SAT launched; no global conclusion.
- F128 exact q3 four-double continuation complete on first 72 geometric representatives/121 code cells (23,760 weighted, no witness); later batches still running. F129 now excludes cap-only q4,k9 geometries 14,24,26 (648 footprints), with three verified smaller DRATs for 14 and full DRAT for 24 plus exact transport to 26. The other six geometries and non-cap cases remain open.
- F130 opens q3,k10/rank5 minimum: complete 972 physical eleven-omission footprints in six orbits; exactly 123 of 2,272 two-dimensional incidence-extension cells ruled out by the rank-two catalogue. 2,149 remain; conditional on the q3 exterior minimum being 10, and not a k10 exclusion.
- Verified extension of F129: full DRAT for 23 (1.03M lemmas) and exact transport to 25 leaves 5/9 cap-only geometries proven closed = 1,080/1,512 physical footprints. Remaining representatives are 57/58 and mates 62/61; one- and two-plane exact pinned tests run, UNKNOWN remains open.
- F131 proves four more pinned-anchor branches `(57,22), (57,26), (58,14), (58,18)` via exact rank-three remainder projections, and `(57,0)` independently via full BDD-strengthened DRAT. Strict proof ledger 18/27 reps and 207/303 physical anchor records at 05:10, with same five whole geometries proved. Joint projected SAT/DRAT waves active. F130 shared-gauge replay removes another 19 cells, 2,130 left. F128 now 239 full cells, 48,600 weighted, zero witness.
- F132 completes 9/9 *cap-only* geometry observations (1,512 footprints) via the six 8×8 outer tiles of rank-three remainders: all 14 final pinned reps eliminated, 816 dense-checked gauge masks. Next: apply same anchor/tile filter to code13 (not necessarily cap-only) on other three-leaf footprints, and adapt to other codes' weight-three anchored relations. The global q4,k9 and rank48 questions are open.
- F133 closes code13 on 23 further geometries using rank-three tiles without needing cap-only flips (total 32 three-leaf geometries, 6,156 footprints). F134 closes all 63 previously surviving code1–9 cells across 21 three-occupied-leaf geometries using rank-two anchored triangle remainders (zero of 65,184 covariances). Five-leaf generalization and unpinned triangles are actively running. Characteristic two only; no ambient rank48 witness.
- F135 completes all q4,k9 code1–9 geometry cells: 63 three-leaf +109 five-leaf =172 (33,804 weighted). Exact 15,984→1,382 literal anchor orbit transport on the five-leaf portion, 268 perturbation signatures, 60,024 complete projection cases and zero triangle covariance. The issues still open are the other q4 code IDs and q3,k9 full-rank; no binary/rational/integer rank48 result.
- F136 closes 29 additional codes11/12 cells on 21 three-occupied-leaf geometries: exact GL5 embedding with literal-split square/marginal covariance restrictions, zero of 13,944 trials (180 domain signatures). Five-occupied versions and code13 remaining are running. Distinct-class codes 14–18 are separate.
- F137 closes cap code13 across all 47 q4,k9 geometries /9,072 physical footprint-code cells. The five-occupied-leaf part independently enumerates all 60,024 compressed gauge cases and zero joint 7-covariance chart matches at all 1,382 anchor representatives, preserving 377,774 positive individual necessary covariances as positives, not solutions. F136 five-leaf GL5 check follows in parallel. Other codes still open.
- F138 eliminates every repeated true quotient label at q4,k9: the outstanding codes11/12 five-leaf 25 cells close by zero of 541,952 exact embedding trials in 472 domain signatures. Only codes14–18 remain, 92 orbit/code cells (18,144 weighted). Updated F113 flip inequalities are now strong in the distinct-label case; joint projection pilot for overlapping triangles is in progress. Still no rank48 in any ring.
- F139 simultaneous projected rank and shared-factor triangle tests close 26 more distinct-label cells (4,968 weighted): q4,k9 now down to 66 cells /13,176 weighted, remaining codes14–18 only. The optional consistent literal projected atom refines 9,174→8,022 viable case/gauge embeddings but no further whole cell yet. Native SAT continuation with joint cuts is running. q3,k9 full-rank ledger has ~8,007/37,373 cells still open at 05:27; pilot continues.
- F140 exact four-triangle physical-star check completes code17 in all three-leaf geometries: 6 new cells (1,296 weighted), 60 q4,k9 distinct-class cells/11,880 weighted remain. All five-leaf code17 cases still have star marginals. Generalizing to 3/4-valent stars in codes14/15/16 next.
- F141: every possible q4,k9 minimum has exactly 10 omissions and length exactly 48. No binary ≤47 scheme exists in the combined quota≤4 and ≤9-exterior window around these nested frames. Six exact eleven-slot output orbits have no twelfth extension; distance removes 648/972, and each of the two remaining 11-slot orbit representatives has empty intersection of allowed-code lists over its ten-slot subfootprints. Not a global rank lower bound.
- F142 is an arithmetic (not quotient-local) theorem: for arbitrarily independently isotoped integral nested Strassen trees, any common GL_n(K)^3 physical gauge over a DVR making every summand integral is scalar×unimodular in each leg. Exact unit cyclic-product bases in all three modes; does not allow term loss mod any prime or under finite individual Laurent limits. It does not exclude other CP deformations or prove exact rank48 impossible.
- F143 adds a sharp 2-adic gauge gap in 13 exact rational rank48 witnesses: scalar×unimodular in all legs preserves 16 nonintegral terms; every nonhomothetic common gauge has ≥28, attained by an elementary one-leg shift in all 13. Robust original anchors lose ≥12 via 65 invariant subspaces, followed by leg-dependent contracted tensors and 128 extra matrix-valued open-cycle graph edges for middle leg homothetic. No rank48 integral in these physical gauge classes (previously ≥16); does not extend to different CP schemes or other formulas.
- F144 extends F143's sharp 16/28 gap to every finite termwise point of all four exact DPS201 axes over P¹(Q₂), by certified polynomial valuation bounds on just two charts per axis (zero unresolved). A fixed elementary shift keeps 20 frozen terms integral everywhere. F145 strengthens the pointwise result differently: arbitrary perturbations of all 48 ordered simple tensors by ambient 4 Z₂ preserve the invariant certificates, hence the sharp gap even allowing unbounded arbitrary physical gauges. These are local arithmetic obstructions, not a global rank bound.
- F146 extends the physical gauge rigidity repertoire: all three binary cyclic linear spans are full for all 80 verified rank49 DPS bank reductions, so any of their integral lifts cannot lose an active term via a common nonunimodular 2-adic physical gauge preserving termwise integrality. The 15 dyadic rational rank48 reference formulas also have full cyclic algebras at every odd prime (power-of-two index after adjoining pair products), so termwise dyadic-preserving rational gauges lie in scalar×GL₄(Z[1/2]) in each leg.
- F147 enlarges F145: the 16 fractional terms can each change by *any integral ambient tensor*, as long as the original 32 integral terms change by multiples of 4 and all perturbed terms are simple. The same sharp 16/≥28 dyadic fractionality survives, via only the 256 scalar and 96 open-cycle mixed edges; fractional/fractional edges not needed. Alternatively all 48 can change by multiples of 2 with guaranteed 16/≥20. All 13 rational reference points, not a global rank claim.
- F148 complete GF₂ triangle-network stage: all eight remaining code14 cells and two code16 cells ruled out (2,160 weighted), leaving only codes15–18, 50 cells and 9,720 weighted. Same gauge/covariance map and exact tight central three-atom decompositions conditioned on every neighboring triangle. Next two exact tests continue on 450,192 canonical map assignments: shared directional linear systems between all tiles and a stronger within-tile network CSP.
- F149 gives a complete two-block precision characterization of the F147 cross-only certificate. Keep all 16 fractional terms free to change by integral errors; up to two anchors from each of two fixed blocks of size16 can also change by multiples of 2 instead of 4, with the same sharp 16/≥28 gap. 14,400 maximal choices on each of 13 points; independent 6,426-mask verifier validates each possible within-block triple obstruction. Not a global rank bound.
- F150 closes all ten remaining code18 cells (K₃,₃ triangular incidence), exact 7,392/7,392 binary rejections, zero cutoffs. The 3×3 grid of literal projected atoms must satisfy all three row and column triangular relations at once; no such projected configuration. q4,k9 now 40 cells /7,776 weighted, only codes15–17. Code15 shrank 8,928→1,488 maps, no full cell yet. No integral rank48.
- F151 closes all ten code15 cells by a cross-tile Gaussian join enforcing one physical factor pair per literal exterior slot. All 1,488 maps left by F150 are negative, zero incomplete. q4,k9 now only codes16/17, 30 orbit/code cells /5,832 weighted; focused joins continue on the survivors. No integral rank48.
- F152 fully excludes q3,k9 **code49**, i.e. full exterior coefficient rank six with three doubled classes on one Fano line; 5,430 final geometry/code49 cells and 1,114,803 physical weighted cases covered by direct exact repeated-line checks or the verified paired-mode exchange. Other q3 codes48/50/51/52/53 remain; continue exact template joins.
- F153 applies the doubled-Fano-line negative certificate also to the code48 shape, which has that same required line plus a separate required singleton center. Complete code48 coverage is 5,679 orbit cells/1,153,575 weighted by line, center and literal-join certificates. q3,k9 now code50/51/52/53 only; four-doubled occupancy code52 continues.
- F154 intersects exact physical cross-tile and within-tile CSP certificates on the same formal maps. All ten code16 cells with three central-leaf omissions excluded, including complete no-cutoff targeted replay 4,368/4,368 negative. q4,k9 now down to 20 cells /3,888 weighted: five code16 cells (`2,3,9,10,11`) and 15 code17. F153 also closed all q3 code48 cells; 91 additional code52 representative joins fully reproduce negatives from cached templates (48,904,104 exact pairing tests), with continued same-singleton/chain/square follow-ups.
- F155 native proof closes code16 geometry cells 10 and 11 (432 weighted). Both native XOR SAT and separate checked plain-CNF DRAT are negative; use exact map domain reconstructed from all six triangular covariances. q4,k9 now down to 18 cells /3,456 weighted: three code16 (2,3,9) and 15 code17. Later proofs use preserved pre-F155 flip ledger for exact replay. No rank48 integral candidate.
- F156 complete code16 cell 9 additionally ruled out by independent native-XOR and DRAT plain-CNF proof. Canonicalizing by the eight verified automorphisms of the full code drops its covariance domain 3072→384. q4,k9 now 17 cells/3,240 weighted; code16 only 2 and3, plus all 15 code17 cells.
- F157 rules out the entire code17 relaxed-zero center sector: 23,040/23,040 maps, 144 heavy gauge rows, zero cutoff, four full rank2 remainders from the 2,069,925 exact atlas must share the same literal center and all seven physical inner gauges. Code17 true nonzero outer-relaxed center remains open; q4 code16 geometry9 closed by F156.
- F158 adds new exact rectangle pivot clauses: if ninth rectangle slot exists and its discrepancy equals an exterior coordinate evaluating one on the eight-row kernel, correcting that discrepancy would delete one exterior and contradict the ≤8 closure. Optional exact no-extra-omission clauses are from F141. Solvers with these flags, atlas-enhanced joins, and the rank-three literal center pins continue.
- F159 rules out every code17 star map admitting a covactor whose selected incidence forces two rank-two local blocks on the heavy outer line, 69,432/69,432 exact no-cutoff pinned-center negatives. Regenerated 209,197 full rank3 native-compatible matrices from 42 verified profiles, 28 possible literal center atoms per anchored matrix. Still all 15 code17 geometries active, 100,416 exact covariance maps; remaining triangle evaluations project onto zero or four independent rank-one directions of the retained eight-slot rectangle.
- **F160 completely closes the q3,k9 binary neighborhood universally** over independently gauged nested Strassen² and all pair modes. F119 closes coefficient rank five; the exact full rank six remainder has 37,373/37,373 geometry-code cells covered (7,663,734 physical weighted), all six codes, zero residual and independent coverage parser. Thus q≤3 implies k≥10 in any binary length≤48 candidate in this neighborhood. This is scoped; the unrestricted problem and q4,k9 are not solved.
- F161 extends the complete-rectangle obstruction to **all exterior counts at one coefficient deficiency** in q3, via augmented 4-bit parity columns and sparse-word rank monotonicity on ≥9 columns; shortening an eight-column cap forces a forbidden k≤8 formula. For q3,k10 a complete rectangle can occur only in the rank-five coefficient sector, which is the next concrete target (F130). No integral R48.
- F162 adds exact four-leaf rank3 projection classes plus a common gauge across all four star covariances at each singleton. Code17 drops 100,416→13,914 maps, and cells 3,51,53 are fully excluded (324 weighted). Q4,k9 now 14 cells /2,916 weighted, code16 geometries2/3 and twelve code17. Exact five-block/same-tuple follow-up continues. No R48 intero.
- F163 starts the q3,k10 full-rectangle/rank-five continuation after F160/F161: exact augmented 5-bit parity census 1,642,144 multisets in 119 true-parabolic orbits, followed by colored within-class rank-two clique/direct-sum packing. Full-rectangle F130 extensions 1,402→982 (66,096 weighted exclusions); 13,548 combined aug/parity cases remain across all four geometries. No integral R48.
- **F164 CODE17 COMPLETELY CLOSED**: joint five-leaf exact projection closes geometry10, then 323,640 full rank-three native-compatible physical matrices from 9,438 compact profiles pin the literal center. Every 13,788 remaining map fails the common physical center join (all 11 residual geometry cells, no cutoff). In q4,k9 only **two code16 geometry cells 2,3 (324 weighted)** remain. F160 already closed q≤3 with k≤9; no unrestricted or integral rank48 result.
- F165 exact four-leaf projections on the six code16 triangles rule out geometry3 entirely. 28,032 maps →876, all in the last remaining q4,k9 cell `(2,16)` (216 weighted). Direct physical literal network and simultaneous five-leaf tests continue. No integer R48.
- F166: final q4,k9 code16 cell negative on its reduced ledger, 438 gauge tuples / 876 maps and zero cutoff. **Important upstream audit correction: do not claim universal F105/F160 or unconditional full q4,k9 yet.** The weighted-rank-equals-actual-rank shortcut in F86/F110 omitted 12 (q3,k8) and 888 (q3,k9) nonnested geometry orbits after safe cuts. Exact repair catalogue and first checks saved locally; q≤2/F84 k≤7 unaffected. See F166.
- **F167 repairs F105 fully**: 12 previously missed skew geometries (2,052 weighted); exact rank2, two-repeated-class line, one-double Fano and two-double square all negative. Complete dimension-five q3,k8 count 510 orbits /97,092. With that predecessor restored, F166's last q4,k9 code16 join is in scope and **q4,k≤9 is universally negative** in GF₂ for any independently gauged nested Strassen² center and all pair modes. F160 q3,k9 universal wording remains suspended pending the separate 888-orbit repair; its exact coded domains remain valid contingent on the ongoing all-64 replay of the earlier triple refinement. No integral R48.
- F168 independently repairs a 32→64 covector loop issue in the original F112 triple search. All 9,378 old rows replayed, six change only to depth3, all six then fully excluded by exact bridge incidence rank ≤3 versus necessary ≥4; no old triple residue. All new 888 F166 geoms also have no triple. Pair-only continuation on 1,220 plausible combined cells in 394 orbits. No global or integral R48.
- F169 independent arithmetic on B's new ambient partial-projector rational family (it moves 16 prior anchors, outside F37): verifies the full Laurent tensor exactly and all three scalar contraction graphs across Q₂*. Sharp optimum 16 2-fractional terms for units and 24 for nonunits under any physical gauge, attained uniformly in the original formula chart. Exact clique covers and 19 parameter regions, no unresolved cells. No integral R48.
- **F170 independently repaired and completed all q3,k9**: 888 formerly missing geometry orbits (187,758 physical selections), all triple configurations rejected, 1,220 pair cells (262,224 weighted) closed 420 by repeated line and 800 by exact literal center, zero unresolved. The corrected inner-major kernel quotient was independently checked for 1,935,846 exact physical images; original F160 pair cells valid plus F168 six amended triple checks. Combined with F167, F82 and F71, every binary ≤48 candidate relative to any independently gauged nested Strassen² must have **k≥10**, in each pair mode (and true q≥3). No integral/global rank48 conclusion; k10 continuation active.
- F171 starts the k10 frontier rigorously: exact corrected 11-omission censuses r6=4,673 orbits/959,382, r7=348,788/74,513,412 (includes b<physical rank). Complete native distance extensions rule out 13 omissions at full r7, hence no binary length≤46 in q3,k10/full rank; at deficient r6, 563 parent orbits can meet distance4 and remain. r5 requires length48. Exact rank2 skyline and quotient-code filters underway. No integral R48.
- **F172 excludes length≤46 for q3,k10 in all coefficient ranks**. Final r6,13-omission branch: 14 orbits/1,458 footprints, 180 exact distance-four trace extensions, 174 rank2-thin and 34 low-word embedding cases on six remaining extensions independently all negative. q3 binaries ≤46 must now give ≥11 exteriors. For length47 only eight full coefficient rank cells (five geoms) and 423 rank6 cells remain after current screens. No integral R48.
- **F173 fully excludes binary q3,k10 length≤47**, not just full coefficient rank. Exact s12 distance census 317 r6 and 999 r7 orbits; quantified last 423+8 code cells all negative (r6 triple exact physical bridge no-go, then exact singleton center/repeated Fano line in both). Thus q3,k10 must have length48 if any candidate exists; length≤47 at that quota needs ≥11 exteriors. Rank48 k10 itself and unrestricted integer problem remain open.
- **F174: any binary length≤46 candidate around any independently gauged Strassen² now requires ≥11 exteriors in each pair mode, all quotas.** q4,k10 full coefficient s13 solved: 14 exact footprints, 200 quotient orbits; last 2 affine-cap cells fail 10,368 exact anchored spoke projections (159,252,480 comparisons; all compatible bridge spans stuck at dim2). 864 basis images and 2,700 anchor targets independently verified. An R47 with exactly ten exteriors must have q4. Work shifts to q4,k10,s12 and q3/k10/s11; no R48 intero.
- F175 exact symbolic arithmetic on both new B three-parameter BA pencil/projector rank48 charts: 128 globally constant non-2-integral cyclic pair contractions each, 64 shared, explicit disjoint matching12 -> no specialization defined in either chart can be termwise integral in any physical isotopy. The lower bound 12 is not asserted attainable there; F169 is sharp only in its one-parameter slice. Five-dimensional chart is being audited separately.
- **F176 rules out termwise 2-integrality everywhere in B's exact new 5D DPS201 family**, after arbitrary common physical gauges. A scalar cycle (1+8u)/2 and an integer combination −32u/(64u²−1) cannot both be 2-integral; independent s-variant and four cross-multiplied identities exactly replayed. This is nonlinear; the constant-cycle approach alone did not reach the 5D chart. Scope is the defined chart, not all rational algorithms.
- **F177: at least eight 2-fractional summands on the entire gauge-saturated Zariski closure of B’s 5D DPS201 family**, including all individually finite gauge-varying degenerations. Independent exact replay: 305 polynomial support obstructions, 191 distinct supports, 175 minimal, 98 contractions; exact transversal number eight. This is a lower bound, not sharp fractionality or a global rank result.
- F178: binary q4,k10,length47 physical frontier reduced to 241 joint mask/code rows, 129 geometry/code cells, 40 geometry orbits by exact two-line shared gauges, 21,486 literal pair endpoints, and complete 10,803,204 rank-three arrays (thick plus thin). Only code193 has no repeated quotient labels. Still a scoped incomplete frontier, not an unrestricted or integral result.
- F177 strengthening: independent exact audit raises the 5D gauge-saturated closure obstruction from eight to **nine** fractional summands: 390 certified supports, 276 distinct/251 minimal, 115 exact contractions.
- **F179 width audit**: F174 reproduced after 10-pivot correction (48 coarse not 54, no addition; exact 432 final matches and 10,368 negative physical anchors unchanged). For F178 use corrected 922 mask/code cells over 377 geometry/code and 92 geometry orbits; the old 241 count is invalid. No integral R48.
- F177 strengthening: independent exact audit (458 certificates, 344 distinct supports/317 minimal, 126 contractions) raises the 5D gauge-saturated closure obstruction to **ten** non-2-integral summands. No sharpness asserted.
- **F180: 14 non-2-integral summands on entire gauge-saturated 5D DPS201 closure.** Separate 16 unit/nonunit regimes and use smaller one-sided support cuts; 458 base +131 added certificates, 229 scalar contractions exact replay, all 16 transversals at least 14. No sharpness or global R48 result.
- F179 binary supplement: require each physical rank≤3 correction to realize its trace under a heavy-gauge tuple in the appropriate exact provenance class; 219,229 physical incidence joins, 343,363 chart checks, 849 mask/code and 358 geometry/code cells across 92 geometries remain (one code, 188, excluded). A common exact tuple for all words still to be enforced.
- F180 upgrade: 180 added one-sided certificates, 255 independently rebuilt scalar contractions, all 16 exact transversals ≥15; hence at least **15 non-2-integral summands** on the entire 5D gauge-saturated closure. Further mod4 refinement started.
- F179 binary supplement 2: all 726,330 fixed heavy tuples in the 263 prior masks replayed, recovering all rank≤3 unions exactly; fixed-tuple shared pair and triangle masks leave 52,464 actual heavy tuples, still 358 geometry/code cells. Literal doubled-class pair checks fit both actual factor representatives on the same heavy tuple and check distinct true quotient classes; smaller projection ledgers preserved.
- **F181 sharp 16**: all 81 nonunit/±1 mod4 regimes on the full gauge-saturated closure force 16 non-2-integral summands, with 458+180+8+81 support records and 322 exact scalar contractions. Rational (0,0,0,0,1) attains 16, Brent 4096/0 and precise val₂ histogram {−2:16,0:32}; not global integer rank48.
- **F182 code196 completely excluded** in binary q4,k10,length47 universally around nested Strassen²: 66 geometry/code cells, 23,760 compatible gauges in 3,960 orbits, 625,266 anchored rows, all rank exactly 2 vs required 5. No integral R48; 292 remaining other-code cells.
- **F183:** binary q4/k10/length47 frontier down to **46 geometry/code over 29 geometry orbits**, only codes 187(8),193(23),194(14),198(1). 144,000 exact one-doubled anchors never span >2; pair–pair class compatibility plus formal independence excludes all other repeated codes. New exact literal triangle atlas for the last four continues.
- F181 arithmetic follow-up: raw-gauge scan of 32,805 exact five-chart points found no total negative 2-valuation smaller than 32. At the sharp origin, an exact rational LP dual proves min total deficit 32 over **all diagonal physical gauges**, even separately allowing real exponent vectors in the relaxation. General nondiagonal isotopies and other parameters are not bounded by this LP.
- **F184 complete:** every binary exact 4×4 formula of at most 47 terms requires ≥11 exterior dyads per pair mode relative to any independently gauged nested Strassen² center. Last q4,k10,s12 cell code198/geom253 exhausted: 632 exact-gauge centers, 8,064 literal stars, 21,248 pair queries and 63,399,296 ambient tests; 496 completions but no common rank-one for even one corner. Independent full ambient replay agrees. Scoped neighborhood theorem; no global or integral R48.
- F185 starts binary length48/k10 q5: exact 422 GL5 label codes and six rank5/11-slot footprints; shared-gauge ranks, 87,888 anchor trials and rectangular shortening leave **46 geometry/code cells**. No closure; exact SAT and q3/q4 continuation pending.
- F186: exact low-rank shortening generalized to coefficient-deficient augmented footprints via δ_D(Φ⁻¹(E)) ⊆ δ_D(Φ⁻¹(V_S)); applies across q3/q4/q5. Injectivity also follows on k11/l48 now from F184. q5 high-weight rank projections remove two more cells (44 remain); q3 and q4 exact shortening jobs active.
- F186 q4/r6,l48,k10 ordinary 294,355 geometry/code positives → 181,804 after 15,032 forced zero-output and 97,519 exact shortening exclusions. 1,200 independent direct GF₂ tests of the shortening identity passed; q3/r5 augmented run continues.
