# A48–A51. Ostruzione integrale in tutte e tre le proiezioni del 313 A33

**Assunzione:** si fissa uno degli span razionali E dei prodotti proiettati del certificato A33, 7×7×9 a 313 prodotti, deficit 45. Si studiano decomposizioni con *tutti* i prodotti della coppia proiettata in E. Non si presume che qualunque algoritmo per lo stesso tensore usi questo E.

## Da rango uno a tagli lineari sul quoziente

Sia E₃ la riduzione del reticolo saturo E∩Z₃^N e sia P₃ il sottospazio generato dai 313 prodotti primitivi originari ridotti mod 3. La saturazione divide una relazione mod 3 per 3 mantenendo il medesimo span razionale, fino a ottenere 313 colonne indipendenti mod 3. Si lavora in Q₃ = E₃/P₃, qui un quoziente di spazi **su F₃** (non il campo p-adico), di dimensione 11, 16, 16 rispettivamente.

Per ciascun taglio, si scelgono due funzionali a,b sul primo fattore. Si raccoglie lo span V dei secondi fattori di tutti i prodotti originari sui quali a o b è attivo. La trasformazione `X ↦ ((a,b)⊗(secondo fattore mod V))(X)` annulla P₃; quindi è ben definita su Q₃. Una matrice di rango uno deve proiettarsi a rango ≤1. Su F₃, le due righe u,v devono soddisfare almeno una di u=0, v=0, u−v=0, u+v=0. Sono quattro alternative **lineari**; il loro prodotto su tagli diversi dà un'unione finita di sottospazi, calcolata esattamente.

## Esito e testimoni

| Fattore escluso | dim quoziente | dim span dei residui ammissibili | dim contrazioni effettive | fetta testimone | valore |
|---|---:|---:|---:|---|---:|
| A | 11 | 8 | 10 | A[0,5] | 2 mod 3 |
| B | 16 | 11 | 15 | B[0,3] | 2 mod 3 |
| C | 16 | 14 | 13 | C[0,6] | 2 mod 3 |

Per C il confronto dimensionale non basta, ma il testimone esplicito dimostra mancata inclusione. Gli indici sono zero-based e nelle forme cicliche A(m,n), B(n,p), C(p,m). L'audit A49 enumera direttamente 88.573 classi proiettive in A (3.280 sopravviventi), e usa intersezioni di nuclei in coordinate parametriche indipendenti dall'eliminazione originaria nei modi B e C. I funzionali ambientali sparsi sono in A51 (annullano tutti i prodotti originali e riproducono i valori nel quoziente). Solo i residui ammissibili **necessariamente** per rango uno sono stati contati: includere falsi positivi rende l'esclusione più forte, non l'inverso.

**Conseguenza:** nessuna decomposizione con termini 3-integrali, di qualunque lunghezza, può conservare anche uno solo di questi tre span razionali. Ogni termine 3-integrale dà un prodotto proiettato riducibile mod 3, di rango ≤1; se è in E, soddisfa i cinque/66/12 tagli del modo relativo. Le loro combinazioni non riproducono la fetta testimone. Non si esclude un 313 intero con tutti e tre gli span diversi.

## Numero di termini che devono uscire e distanza da flip puri

Applicando tutti i funzionali che annullano lo span ammissibile si ottiene, sul tensore effettivo, una matrice di rango **2 / 5 / 2** nei tre modi. Ogni termine con prodotto proiettato ancora in E contribuisce zero, e ogni termine esterno aggiunge al più una colonna di rango uno. Un algoritmo 3-integrale deve dunque avere almeno **2 / 5 / 2** prodotti proiettati fuori dal vecchio E rispettivo. Non si sommano i tre numeri: un termine può uscire da più proiezioni. Anche lo span dei fattori omessi dei termini esterni deve contenere il relativo spazio testimone (A51).

Corollario per sequenze di soli flip: dalla decomposizione A33, per un modo fissato, la dimensione razionale dello span dei fattori omessi dei termini con prodotto fuori da E cresce di **al più uno per flip**. Se il flip condivide il fattore omesso, i due termini modificati hanno lo stesso fattore omesso, quindi possono aggiungere una sola direzione. Se condivide un fattore incluso, altera un solo prodotto proiettato aggiungendo un multiplo dell'altro, e aggiorna in modo complementare i fattori omessi: non crea uscite se entrambi i vecchi prodotti erano dentro E, altrimenti tutta la variazione usa al più la seconda direzione oltre allo span già esterno. Alla partenza la dimensione è zero. Il testimone del modo B impone pertanto **almeno cinque flip elementari** a partire da A33 per giungere a un algoritmo interamente 3-integrale. L'argomento non si estende alle mosse plus o a trasformazioni che non siano due-prodotti.

Artefatti: `FMM-A48-mode*-residue-quotient-cuts.json`, `FMM-A49-mode*-residue-obstruction-audit.json`, `FMM-A51-external-term-floor.json`.
