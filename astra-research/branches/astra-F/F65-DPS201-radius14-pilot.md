# F65 — DPS201 radius 14 starts; completed prefix only

F64 rules out preserving 36 or more literal terms in binary rank ≤48
around the certified DPS201 binary rank-49 orbit. The new objective is
to exclude preserving 35; changing at least 14 terms is the already
proved bound. All work here is local and binary.

The full 14-removal monotone-pruning census is running. It fuses the
two-mode peel of F62 into the C++ traversal. This is safe because
F64 is now complete: any peeled candidate subset would descend to
a previously excluded subset of size at most thirteen. The fused
implementation recalculates both required rank equalities for every
peel witness. Independent control on all 461,558 already-deep
radius-13 masks found exactly the same 11,720 unpeeled subsets as
the original Python implementation. The particular valid block
chosen can differ, so block-size tallies of the two implementations
are not asserted equal.

A complete prefix copied before the early pilot contained 4,183
unpeeled masks, all with at least one ten-dimensional marginal, and
3,865 exact relation-code types. **All these pilot masks are now
excluded.** The proof is the direct extension of F64: at marginal
dimension ten, a replacement of at most thirteen terms would force
exactly three quotient dimensions in the ambient pairspan by F59,
and exactly thirteen terms. First compute a lower bound from each
binary single-direction quotient. If the projected lower bound
exceeds twelve, that direction cannot occur; if all such bounds
exceed eleven, each selected direction is distinct. Also an
eligible set must span the corresponding concise marginal. A
nonempty case still undergoes the exact quotient-three Fano search
restricted to its allowed dyads and allowed third labels. Ordinary
Koszul rank separately excludes many pilot cases. Closed pilot
records can transfer to the eventual full census only by
explicitly checking identical relation codes and local coordinates.

The widened 10×10 pair implementation is 128-bit and was checked
on a planted positive affine-cap tensor of target rank thirteen.
The single-direction C++ scan retained the planted factor choices,
and the filtered Fano replay recovered three models including the
plant, each verified in all tensor coefficients. Its calculated
single-direction Koszul ranks also matched independent Python rank
computations on selected quotients of this width.

Replay (inside class-seeds/arbitrary-single):

    { head -50 ../../rank48-public/full_binary_rank49_population_flips.in;
      cat pair49_deep_removals_0_n13.txt; } |
      ./pair49_deep_removals_peel.run 13 9 masks given
    head -50 ../../rank48-public/full_binary_rank49_population_flips.in |
      ./pair49_deep_removals_peel.run 14 10 masks \
      > pair49_deep_removals_0_n14.txt 2>pair49_deep_removals_0_n14_peel.log
    python3 -B deep_removals_types_match.py 14
    python3 -B pair49_n14_import_pilot.py
    python3 -B pair49_n13_high_koszul.py --radius 14 --class-tag '' --top 0
    python3 -B pair49_n12_local_fano.py --n 14 --already-peeled \
      --prior-closed --restrict-koszul --engine deep_local_fano_frontier128_filter.run

Pilot files use suffix _pilot. The full census writes an unpeeled
only stream, whereas the stderr certificate counts *all* deep masks
and exactly reconciles total, pruned, peeled and remaining. Do not
treat the currently growing partial stream as the full census.
No radius-fourteen or ambient rank-48 solution is claimed here.

## Piloti bassi: capacità per direzione dal quoziente

Per una ricerca di lunghezza r, se il quoziente nel modo m lungo
u richiede almeno b_m(u) prodotti, u può apparire al più
r−b_m(u) volte. Questo è un vincolo **per direzione**, anche
quando un'altra direzione dello stesso modo può apparire più
volte. Inoltre le direzioni di capacità positiva devono
generare ogni marginale concisa. Tale test, applicato anche alla
lunghezza r−1, può giustificare la premessa di minimalità del
SAT alla lunghezza r (e quindi il divieto dei dyad ripetuti).
I rari raggi senza certificato sufficiente ammettono una
seconda scansione di quozienti. Il certificato conserva tutti
i ranghi di tale secondo livello, senza chiamarli singole
contrazioni di Koszul.

Per il peeling bipartito, fissata attiva una direzione u nel
primo modo, un limite inferiore ≥r dopo il doppio quoziente
vieta la direzione v nel secondo modo. Se il limite vale r−1,
le eventuali occorrenze di u e v devono coincidere in un solo
prodotto, perché al più un prodotto può scomparire: l'intero
insieme di tali v può contribuire **al massimo un solo prodotto**.
Si sommano per le altre v le capacità certificate individuali.
Un totale sotto r implica che u è impossibile. Dopo ogni passo
si ricontrollano span e capacità di ciascun modo.

    python3 -B pair49_n14_checkpoint.py
    python3 -B pair49_n14_low_two_step.py --strong
    python3 -B pair49_n13_eligible_peeling.py --radius 14 --rank 13 \
      --bounds pair49_n14_low_two_step_prefix.json --tag _prefix_multiplicity \
      --multiplicity --timeout 12 --quick
    python3 -B pair49_n13_deep_exact_queue.py --radius 14 --rank 13 \
      --bounds pair49_n14_low_two_step_prefix.json \
      --peeling pair49_n14_deep_eligible_peeling_lowpilot.jsonl \
      --tag _prefix_multiplicity --seconds 120 --limit 24

Il doppio test di span promuove a 13 il limite dei due tipi bassi
119 e 166 del pilot. Il peeling con capacità diverse da uno
chiude direttamente il tipo 94; il SAT forte con capacità
individuali chiude fra i primi i tipi 194 e 149. L'unione è
ricalcolata dagli insiemi di maschere, mai sommando le code.

## Piloti: clausole da un piano dello stesso modo

Il quoziente lungo il piano spaziato da u,v elimina i prodotti
etichettati u, v e u+v in quel modo. Se il suo limite inferiore
verificato è b, queste tre direzioni possono occupare al massimo
r−b prodotti. A b≥r si bannano tutte e tre; a b=r−1 sono
mutuamente esclusive, con capacità individuale uno. Per ogni
tipo, il piccolo SAT dei soli conteggi impone anche che nessun
funzionale lineare nonzero si annulli su tutte le direzioni
attive. Riusa le relazioni da proiezioni in due modi: una
coppia vietata non può essere attiva; quando deve apparire
nello stesso prodotto, una direzione non può avere due
vicini distinti forzati nello stesso altro modo.

Questa astrazione è sufficiente per escludere ulteriori 25
maschere senza risolvere le equazioni cubiche del tensore.
Le istanze UNSAT hanno replay DRAT indipendente; le numerose
istanze SAT del rilassamento non sono schemi di moltiplicazione.
A 05:45 CET restano sette maschere del prefisso di 10.183;
la traversata integrale delle scelte è ancora in corso, già
oltre 542 miliardi su 675.248.872.536. Nessuna asserzione
di chiusura dell'intero raggio 14 al solo checkpoint.

    python3 -B pair49_n14_direction_plane.py --cross \
      --tag _span_and_cross --max-rows 55 --timeout 20
    python3 -B pair49_n14_direction_plane.py --cross \
      --tag _plane2_and_slices --plane-deficit 2 --slice-count 32 \
      --max-rows 180 --max-allowed 200 --timeout 21
    python3 -B pair49_n14_checkpoint.py

## Secondo prefisso chiuso (05:48 CET)

Con il replay aggiuntivo del tipo 167 (due maschere del lowpilot,
una ancora nel prefisso) restano **zero** casi nelle prime
**10.183** foglie del censimento a raggio 14. Il rilassamento
impiega 15.385 tagli di rango tra coppie di modi, proiezioni di
piani nello stesso modo che perdono al massimo due prodotti,
vincoli di supporto delle slice e concisione. DRAT verificato
in pair49_n14_same_mode_plane_167_rescue167.drat.log.
La scansione del censimento oltre il prefisso non viene
contata per questo risultato.

Come variante di replay dei gadget di quota tre, il motore
deep_local_fano_frontier128_anchor.cpp usa i bucket con una
differenza di rango due per ancorare una retta. I vincoli F59
rendono questo ancoraggio obbligatorio nei casi di almeno
cinque punti attivi. Per trovare le adiacenze a un punto
si usa lookup diretto o la fattorizzazione rank≤2, secondo
la dimensione del dominio. I cinque test positivi indipendenti
su 128 bit comprendono occupazioni 4/5/6/7 e il ramo
fattorizzato largo; tutte le liste coincidono con il motore
Fano precedente. È una variante di replay, non un nuovo
certificato di rango da sola.

Il C++ local_koszul_bulk usa la stessa mappa esterna ordinaria
su righe a bit, ferma una singola eliminazione appena supera
il bound desiderato e non deduce il rango effettivo oltre
quel taglio. Sul controllo esatto di 100 tipi del pilot2 e
30 piante casuali i risultati coincidono tutti, con rango
di matrice troncato esattamente quando previsto (0,743 s
rispetto a 8,632 s nel replay). Il driver della coda high
fa anche un confronto Python ogni 257 tipi; --python
disattiva il percorso C++ per un replay indipendente.

## Censimento completo r14, certificazione locale ancora aperta

La traversata ha completato tutte le **675.248.872.536**
scelte di 14 tra 49: **675.239.950.730** potate per rango
marginale, **8.921.806** profonde. Il peel in due modi
ne chiude **8.755.023** (8.746.589 blocchi da uno,
8.237 da tre, 185 da quattro e 12 da cinque).
Restano **166.783** foglie da riconciliare con i certificati
locali. Al primo checkpoint dopo la traversata più di
11.000 sono già certificate e il prefisso originario
10.183/10.183 è chiuso. L'esclusione dell'intero raggio 14
non si deduce dal censimento.

Il trasferimento pilot→censimento verifica l'identità di
ciascun insieme di maschere nella nuova classe. Quando
cambia il sistema di coordinate del rappresentante, salva
la permutazione dei prodotti e dei modi e tre mappe lineari
invertibili, ricontrollate su tutti i fattori vecchi e su
tutti i coefficienti del tensore locale. I calcoli del
pilot non vengono etichettati come eseguiti nel nuovo
chart senza questo trasporto.
