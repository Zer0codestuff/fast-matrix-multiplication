# F67 — Codici dei fattori e profili di rango, un filtro esatto diverso dal CP

Sia T un tensore conciso in un modo di dimensione d e si
supponga una decomposizione binaria di k=d+4 prodotti
nonzero. La mappa lineare che manda il funzionale u del
modo nella parola dei k coefficienti dei prodotti è
iniettiva: se il coefficiente di ogni prodotto è zero,
la slice è zero, quindi u=0. L'immagine C è un codice
lineare binario [k,d]. Ogni coordinata è attiva per
almeno un funzionale: il duale C^perp non contiene parole
di peso uno. Una decomposizione più corta si può portare
esattamente a k sdoppiando un fattore nonzero in due vettori
nonzero (dimensione almeno due). Pertanto l'esclusione di
tutti i codici di lunghezza k è anche un'esclusione ≤k,
senza assumere direzioni distinte o indipendenza dei dyad.

## Atlante finito e confronto dei profili

Una matrice di parità ha quattro righe indipendenti.
È sufficiente enumerarne i multinsiemi di k colonne in
F2^4, inclusi lo zero e le ripetizioni, perché la
permutazione delle k coordinate non cambia il problema.
Per i 15 caratteri nonzero si computano i pesi delle
parole duali. Si scartano solo peso zero (parità non
indipendente) o peso uno (fattore nullo). Da questa
tabella si ricava lo spettro di C per ortogonalità:
la somma dei caratteri duali 1/16 sul coefficiente
binario vale uno esattamente sul codice.

Una slice associata alla parola c ha rango matriciale
al più wt(c). All'inizio si impone la dominazione di
tutte le distribuzioni cumulative dei pesi di C da
parte delle distribuzioni dei ranghi delle slice. Poi
si ricostruiscono le orbite delle tabelle sopravvissute
sotto tutte le 20.160 matrici GL4; il replay verifica che
l'unione delle orbite conti precisamente tutti i
multinsiemi con spettri eleggibili. L'ordine delle
colonne è irrilevante alla compatibilità così definita.

Per ciascuna orbita, si visitano esattamente gli
isomorfismi lineari dal codice allo spazio delle slice:
si sceglie una base del codice in ordine di peso
crescente, si estende il suo nuovo coset nello spazio
di arrivo e si impongono insieme tutte le disuguaglianze
di rango. Le immagini devono restare indipendenti.
Il replay protegge un budget: UNKNOWN non conta.
Una mappa compatibile è solo necessaria, non è una
decomposizione del tensore.

Taglio aggiuntivo: due parole c,c' contribuiscono insieme
al fascio di due slice tramite al più |supp(c) union
supp(c')| prodotti. Un Koszul ordinario sul loro fascio
proiettato è perciò un limite inferiore a tale unione.
Per i tipi a dimensione sette il replay salva i ranghi
su tutti i 2.667 piani duali. La ricerca controlla
ogni nuovo piano quando la sua base è assegnata.

## Risultati locali verificati

Nel raggio dodici di Strassen², i tipi 13 e 15 (12 e 1
maschere) non ammettono una sola compatibilità: il filtro
spettrale lascia rispettivamente 34 e 12 orbite GL4,
tutte dichiarate impossibili dalla visita esatta senza
troncamenti. Nel tipo 14 (12 maschere), 97 di 98 orbite
sono impossibili già usando le slice singole; l'ultima
è impossibile con i 2.667 piani Koszul. Sono **25**
maschere effettivamente chiuse in aggiunta alle altre
tecniche; i modelli sintetici positivi sono recuperati
anche con i piani. Il profilo di rango, da solo, non
chiude gli altri tipi non elencati.

Censimento ausiliario DPS201 r14 lowwide: sui 408 tipi
(1.535 maschere) il solo spettro semplice esaustivo di
codici [13,9] esclude 174 maschere, tutte già nell'unione
di altre prove; non va aggiunto un nuovo conteggio
indipendente. Sul quartetto di quota quattro, il filtro
delle sole cardinalità di ombre rango≤3/4/5 non è di
per sé sufficiente nel medesimo pilot.

    cd class-seeds/arbitrary-single
    clang++ -O3 -std=c++17 local_factor_code_weight.cpp -o local_factor_code_weight.run
    clang++ -O3 -std=c++17 local_factor_code_isom.cpp -o local_factor_code_isom.run
    ./local_factor_code_weight.run 11 > local_factor_code_weight_dual11.txt
    python3 -B local_factor_code_isom_replay.py 15 13 14
    python3 -B local_factor_code_isom_replay.py --pairs 14
    python3 -B local_factor_code_isom_control.py
    python3 -B strassen_nested_7_overlap_checkpoint.py 12

Nessuna nuova decomposizione binaria a rango 48 o
intera a rango 48 è dedotta da questo filtro.

## Ultimo tipo n12 chiuso da restrizioni a dimensione tre

Il tipo 7 (216 maschere) conserva 441 orbite ai soli
spettri in modo 2. La visita con le slice e i 2.667 piani
ne esclude 440; per l'ultima si aggiungono esattamente tutti
gli **11.811** sottospazi duali tridimensionali. La
relativa restrizione del tensore ha limite inferiore
Koszul non superiore alla cardinalità dell'unione dei
supporti di una base del sottocodice. È un vincolo
necessario indipendente dalla scelta di base. La visita
finale esclude tutte e 441 (1.001.713 estensioni visitate
nel solo replay conclusivo che riusa le 440 negative);
nessun UNKNOWN e nessuna compatibilità. La pianta
positiva passa anche i vincoli tridimensionali.

    python3 -B local_factor_code_isom_replay.py --mode 2 --pairs --budget 600000 7
    python3 -B local_factor_code_isom_replay.py --mode 2 --triples --reuse --budget 1800000 7

L'unione del raggio dodici è ora chiusa con 277 maschere
attribuite all'atlante dopo Fano e CP. I tipi 6, 8, 9,
10, 11 e 12 hanno anche replay completi negativi
dei codici e delle due-slice, in parte alternativi
al CP; non vanno contati due volte.
