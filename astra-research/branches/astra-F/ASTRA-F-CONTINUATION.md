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
