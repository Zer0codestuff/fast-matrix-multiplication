# Composizione del ponte di rango C con un circuito additivo arbitrario B

## Garanzia di trasferimento: un prodotto in meno, al massimo 15 lineari aggiuntive

Per una fattorizzazione cui si applica l'identità primaria del ponte simbolico di C (definizioni in `../astra-C/C-FMM-17-symbolic-boundary-bridge.md`), si può mantenere tutto il circuito additivo precedente. Valgono lo stesso modello con segni/alias gratuiti, add/sub binaria a costo 1, una scalatura nonunitaria a costo 1, un peso scalare per prodotto, e razionali centrali. Si assume che i circuiti precedenti calcolino i fattori con qualunque gauge nonzero noto o, per il terzo fattore, il loro duale d'uscita.

Siano le vecchie forme A `A1=L+P`, `A2=L−Q`, `A3=P`, `A4=Q−L/2`, `A5=D`, e le vecchie forme B `F,H,G,J,U`. Le quattro nuove coppie A/B possono essere ottenute usando soltanto:

- A: `P+Q=A1−A2`, `P=A3`, `V=A3+2·A4`, `V−D=V−A5`. Sono tre nuove somme binarie al più, riusando V.
- B: `H−2F`, `G−J`, `J+U`, `U`. Sono tre nuove somme binarie al più.
- Il fattore d'uscita di ogni nuovo prodotto è proporzionale a uno tra `X,Y,Z` già calcolati. Si usa il segnale esistente, spostandone il rapporto di scala sul peso del prodotto. Tutti gli altri termini mantengono segnali e pesi precedenti.

Se due segnali disponibili sono già riscalati, un nuovo segnale `a·u+b·v` si può riscalare per rendere unitario uno dei due coefficienti della sua somma: **al massimo una nuova scalatura per somma**, dunque al massimo sei scalature locali. I quattro prodotti nuovi possono richiedere al massimo quattro pesi nonunitari più di prima (ignorando prudentemente i pesi dei cinque termini eliminati). Il circuito per le forme C mantiene tutti i segnali e cambia solo la lista delle uscite da `r` a `r−1`: nella **trasposta** questo riduce le addizioni di una, prima di eventuale pruning. Quindi: ≤5 add/sub nette, ≤10 scalature nette, ≤15 lineari nette, e un prodotto in meno. Se le forme normali usate nei file sono ridefinite per fattori nonunitari, quei rapporti si compensano negli stessi pesi; non è richiesta la medesima normalizzazione del generatore.

Questo è un upper bound di trasferimento per il ponte e per la classe di schemi cui si applica, non una minimalità. Non implica che un qualsiasi abbassamento del rango sia altrettanto economico.

## Applicazione ai file concreti

L'innesto `graft_triangle_bridge.py OLD-CERT.json 14x16x16-C` usa le rappresentazioni sparse originali, ricostruendo esattamente le cinque forme nuove. I risultati `GRAFT2-*` usano anche le nuove forme già costruite. I casi concretamente verificati hanno il previsto incremento di **5 add/sub** nette rispetto all'incumbent precedente; overhead lineare complessivo +12 (14×16×16), +9 (17×20×20), +13 (21×26×26) prima della rifinitura. Gli audit razionali, il verifier C++ delle equazioni tensoriali e i test con esecuzione densa confermano i tre casi scelti. La ricompilazione completa di 14×16×16, indipendente dall'innesto, è arrivata a **2.098 prodotti e 18.857 lineari**, contro 2.099 e 18.917 del vecchio circuito ottimizzato: in questo confronto il risparmio è su entrambe le categorie.

Anche 17×20×20 migliora il confronto su entrambe le categorie: m3753 innestato e rifinito a 31.024 lineari, contro m3754 a 31.139. La ricompilazione da zero dà 31.059; questo distingue la qualità del riuso dalla sola convenienza della forma nuova. `B-C-JOINT-STATUS.json` è l'indice separato dei migliori certificati con rango ridotto.

Il controllo GL₂ sulla coppia a fattore C comune prova anche trasformazioni minori senza cambiare prodotto o tensore (`triangle_shear.py`). Ogni variante esportata verifica esattamente tutte le coordinate della coppia alterata; il migliore piccolo innesto alternativo scende a 18.927 prima della rifinitura, e non batte la ricompilazione 18.857. Nessuna rivendicazione di un nuovo rango oltre quello ottenuto da C.

### Migliori circuiti congiunti certificati

| Formato Q | Prodotti | Lineari | Add/sub | Scale locali + prodotto | Δ vs precedente B |
|---|---:|---:|---:|---:|---:|
| 14×16×16 | 2.098 | **18.857** | 16.711 | 1.670 + 476 | −1 prodotto, −60 lineari |
| 17×20×20 | 3.753 | **31.024** | 28.592 | 2.231 + 201 | −1 prodotto, −115 lineari |
| 21×26×26 | 7.512 | **58.112** | 54.575 | 3.222 + 315 | −1 prodotto, −52 lineari |

L’audit simbolico e quattro prove dense intere/razionali ciascuna passano sui tre certificati selezionati. Tutti i coefficienti del tensore di C passano il controllo C++; questi numeri non dichiarano un primato pubblico.

## Rinforzo verificato: 26 diretti e 44 derivati a overhead ≤13

`B-C-TRANSFER-CERTIFICATES.json` verifica sui 26 file diretti (hash dei file C controllati) che risultano esattamente due forme D-A e tre D-B non proporzionali a quelle vecchie, nessuna nella terza gamba. Ciascuna delle cinque ha una ricetta binaria esatta da forme precedenti. Quindi per ognuno: **≤4 add/sub nette, ≤9 scalature, ≤13 lineari totali**, contro il precedente circuito nel medesimo modello. Le forme identiche usano alias, e il conteggio −1 della dualizzazione resta valido. `replay_joint_transfer.py` è l'auditor separato dei dati e dei prodotti sostituiti 5→4.

`B-C-SPLIT-TRANSFER-CERTIFICATES.json`, prodotto da `propagate_joint_bound.py`, ricostruisce anche i 70 alberi geometricamente validi (44 derivati + 26 diretti): ogni albero usa **esattamente una foglia bridge**, le altre foglie sono invariate; le somme dei ranghi delle foglie sono verificate sia per la chiusura precedente sia per quella nuova dai dati del progetto. Ogni nodo interno divide una dimensione; le eventuali addizioni dei risultati parziali sono identiche tra i due alberi. Perciò il limite **+13 lineari per −1 bilineare** vale anche nei 44 derivati **rispetto alla stessa decomposizione costruita con la vecchia foglia**. Ciò non confronta il costo con tutti gli algoritmi di rango precedente. Se una foglia viene permutata con trasposizioni, entrambe le versioni ricevono la stessa correzione di dimensione e l'overhead non cambia.

### Crossover garantito dell'innesto

Con foglie classiche `b×b`, perdere al massimo 15 operazioni di blocco lineari per risparmiare un prodotto di blocco assicura un risparmio aritmetico stretto per `b≥9`: la differenza è almeno `b²(2b−1−15)`. Il limite certificato +13 per i 70 casi in tabella porta la garanzia a `b≥8`. Come negli altri confronti, questo è un conto unitario, non una misura del runtime.

## Miglioramento con il compilatore parametrico E12

La gamba centrale del nuovo circuito parametrico (vedi E12-CUBIC-SAVING.md) è competitiva anche sul formato 21×26×26 fisso. Un audit esatto ha provato che le 7.513 triple delle linee di fattore nell'archivio orbit-native E12 d13 coincidono in ordine con lo schema privato usato prima. La combinazione della gamba centrale parametrica con le due mappe esterne del DAG precedente e successiva discesa di gauge dà **7.513 prodotti e 56.784 lineari**, contro 58.164. Il ponte C17 innestato e rifinito dà **7.512 prodotti e 56.778 lineari**, contro i 58.112 del precedente miglior circuito a quel rango. Le nuove misure sono indipendenti e confrontabili con identico modello. I certificati sono REG512-E12-MIX-010-21x26x26.json e REG512-E12-REG-GRAFT3-21x26x26-C.json; entrambi hanno passato l'audit SHA e la verifica esatta di ogni forma. La combinazione a rango 7.512 conserva il digest del test tensoriale completo C.
