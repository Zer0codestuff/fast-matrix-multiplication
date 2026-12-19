# FMM-F60. Nuovi punti di partenza integrali fuori dall'orbita DPS201

Per non limitare la ricerca costruttiva all'unica orbita binaria DPS201, costruisco algoritmi esatti a 49 via Strassen 2×2 esterno e sette foglie Strassen 2×2 interne. Su ciascuna foglia scelgo un'isotopia GL2³ indipendente dalle altre, sollevata con matrici intere unimodulari. Questo non è un'unica isotopia ambiente e non richiede alcuna congruenza numerica: ogni foglia verifica lo stesso tensore locale e quindi la composizione verifica il tensore 4×4. Le foglie sono variate prima della composizione, non si modifica un punto razionale del ramo DPS201.

Il generatore verifica **tutte le 4.096 coordinate esattamente sui coefficienti interi** in ciascuno dei 265 schemi distinti in binario prodotti dal campione di 320 tentativi. I loro tre pairspan binari sono sempre di rango 49. Tutti sono fuori dall'orbita GL4³/parastrofe DPS201: in ciascun modo i ranghi delle 49 matrici fattore sono 36 di rango1, 12 di rango2, e una di rango4 (somma totale sui tre modi 192); DPS201 ha 34 di rango1, 13 di rango2 e due di rango3 per modo (totale 198). Questo è un invariante esatto, non afferma che tutti i 265 siano in orbite distinte tra loro.

Sono in corso transizioni locali (flip integrali, piccoli ampliamenti) e contrazioni dyadiche modulo2 da alcuni di questi punti. Altra perturbazione verificata: sostituire una delle sette foglie con lo schema ingenuo a otto prodotti dà semi esatti a 50, di geometria non identica ai singoli split di un termine; si possono tentare riduzioni di due prodotti e verificare ogni checkpoint in 4.096 coordinate. I test finora non sono un record di rango né un'esclusione globale.

    cd class-seeds/arbitrary-single
    python3 -B strassen_nested_seed49.py --count 320
    python3 -B strassen_nested_hunt.py --steps 100000
    python3 -B pair49_escape_single.py --nested 5081 --end 12
    python3 -B strassen_nested_naive50.py --steps 150000

## Strassen² standard: chiusa la quota dyadica ≤2 (05:53 CET)

Il seed 7 (sette foglie Strassen non retoccate) ha 49 dyad
nativi indipendenti in ciascun modo, con 49 fattori individuali
nonzero e distinti per modo. Per il modo 0:
- i test esatti F59 di quota zero/uno non danno possibili basi;
- le tre classi attive in quota due si risolvono con 31.108
  somme native rank3 o 1.478 somme native di rango al più due
  e l'ancora al bucket pesante. Si cumulano 405.078 piani,
  1.434 idonei, 513.840 selezioni. Zero candidati;
- i resti lowrank thin/rook danno 7.056 configurazioni
  coerenti, nessun supporto con corango tre;
- due classi attive ed entrambe pesanti: 18.540 piani,
  926.382 selezioni, zero candidati. Se una classe è sottile,
  la somma dei fattori C al suo interno dev'essere zero (le due
  classi sono indipendenti). I suoi al più due dyad possono
  essere cancellati o concentrati in un singolo dyad nativo,
  ricadendo in quota uno senza aumentare la lunghezza.

I cambi di modo ciclici inviano l'insieme dei 49 prodotti
binari **esattamente in sé**; lo stesso vale per le permutazioni
dispari dei modi con la trasposizione in tutti e tre. Il
replay strassen_nested_q2_symmetry.py verifica l'azione
sui prodotti e tutte le 4.096 coordinate ambientali binarie.
Quindi l'esclusione vale in ciascuno dei tre modi, non servono
censimenti ridondanti. Si tratta di un **secondo punto di
partenza fuori dall'orbita DPS201** per cui un qualsiasi
binario ≤48 dovrebbe avere almeno tre direzioni dyadiche
esterne in ogni modo, e quindi anche di una condizione
necessaria per un eventuale Z48. Non si generalizza ai 264
altri semi annidati perturbati. Nessun rango 48 su Z trovato.

## Strassen² standard: chiusura del vicinato di undici rimozioni

L'argomento di F59 che incrocia i 49−n dyad nativi mantenuti
con le fette residuali di dimensione d vale anche qui. Nei
tre modi deve valere d≤n−4. Il censimento non trova **nessuna**
scelta che soddisfi simultaneamente questi vincoli fino a
n=10 (8.217.822.536 scelte esatte a n=10). A n=11 trova
3.822 scelte profonde su **29.135.916.264**. Di queste:
420 si riducono a un caso precedente tramite due-mode peel
a blocco uno; le altre 3.402 sono in **28** tipi di relazioni
invertibili, tutti chiusi. Il Koszul ordinario chiude 12,
le direzioni necessarie Koszul 36, e l'enumerazione Fano
senza vincoli extra DPS201 chiude le restanti 3.354.
Non compare nessun candidato.

Ne segue che **nessun binario ≤48 condivide 38 o più dei 49
prodotti** di Strassen² standard. È un secondo centro, non
un rafforzamento del già diverso bound DPS201. Se un eventuale
algoritmo intero ha questa riduzione, deve cambiare almeno
dodici prodotti. Non si escludono gli schemi che non
appartengono a questo vicinato.

    cd class-seeds/arbitrary-single
    ./pair49_deep_removals_peel.run 11 7 masks \
      < strassen_nested_seed49_5081_7.in > strassen_nested_7_n11_unpeeled.txt
    python3 -B deep_removals_types_match.py 11 --tag _nested7 \
      --source strassen_nested_7_n11_unpeeled.txt \
      --seed-source strassen_nested_seed49_5081_7.in
    python3 -B strassen_nested_7_local_search.py --radius 11

Censimento a raggio 12 in corso; l'uscita .tmp non è completa.

## Strassen² standard: chiusura esatta a dodici rimozioni

Su **92.263.734.836** scelte esatte di 12 tra 49, 177.403
sono profonde; 173.448 si riducono a un raggio già chiuso
(172.008 peel di un prodotto, 1.440 peel di tre).
Le rimanenti 3.955 sono in **16** tipi di relazioni. Tutte
sono escluse: 3.318 Fano/Koszul a marginale massima 8,
360 CP esatto negli 11 tipi a marginale massima 7, e
277 mediante l'atlante dei codici di F67, con unione
senza doppio conteggio. **Nessun binario ≤48 conserva
almeno 37 dei 49 prodotti di Strassen² standard.**
Equivalentemente, ne deve cambiare almeno 13. Vale come
condizione necessaria anche sulla riduzione di un intero.
Non è un lower bound globale.

Sono inoltre certificate **432** simmetrie di questi
prodotti (4 generatori) ottenute analizzando tutte le
permutazioni dei 7 prodotti Strassen, componendo la
stessa permutazione dei modi nei due livelli e permettendo
lo scambio dei due livelli. Per ogni azione è verificato
il cambio di base invertibile sui 16 fattori per modo;
si verifica la chiusura dei generatori e l'immagine
dell'intero tensore. Sulle 3.955 maschere del r12 restano
38 rappresentanti di orbita, poi le stesse **16** classi
di relazioni esatte del replay completo. Il raggio 13 è
in scansione, non è ancora chiuso.

    python3 -B strassen_nested_7_automorphisms.py
    python3 -B strassen_nested_7_overlap_checkpoint.py 11 12
