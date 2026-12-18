# FMM-F02. Irriducibilità locale dello schema intero ancorato e circuito da 212 addizioni

**Ambito.** Partiamo dall'esatto completamento AlphaTensor-47 + 3 di F01. Un'ostruzione chirurgica vieta certe sostituzioni di *sottoinsiemi dei suoi termini*, non tutte le deformazioni, i flip o i completamenti di rango 49. Il circuito conta operazioni di anello (addizioni e sottrazioni binarie, raddoppi inclusi; copie e segni liberi); non è un record di addizioni per 4×4 senza vincolo di specializzazione binaria.

## 1. Nessuna sostituzione di al più sei termini, anche sopra la chiusura algebrica di Q

**Teorema sul file esatto `at50_integer_factors.json` di F01.** Per ogni sottoinsieme non vuoto di ≤6 dei suoi 50 prodotti, il tensore rappresentato dai prodotti scelti ha rango eguale al numero scelto, anche sopra la chiusura algebrica di Q. Dunque non si può eliminare un prodotto cambiando soltanto i fattori di un sottoblocco di al più sei termini e mantenendo tutti gli altri invariati. Non si presume che un algoritmo di rango49 debba essere ottenuto con tale sostituzione.

È sufficiente verificare tutti i sottoinsiemi da **sei**: se esistesse una riduzione da s<6 a ≤s−1, aggiungere altri 6−s termini immutati darebbe una riduzione da sei a ≤5. In ognuno dei tre modi gli **insiemi di tutti i 50 prodotti degli altri due fattori** sono linearmente indipendenti già modulo 3 (rango 50 contatori indipendenti). Ne segue su Q, e su ogni estensione, che il rango di ciascun flattening del sottotensore è il rango della matrice dei singoli fattori su quell'asse. Un candidato di sei termini deve dunque contenere un circuito modulo 3 in **ciascuno** dei tre assi; dipendenze extra modulo 3 sono ammesse come falsi positivi, non scartano sottinsiemi da verificare.

**Prefiltro completo.** `ternary_circuits.cpp` genera tutte le somme firmate nonempty di 1–3 vettori di ogni modo su **F₃**, e raggruppa le somme nonzero per direzione proiettiva. Ogni dipendenza minimale a 4–6 termini si separa in due metà non vuote di dimensione al più 3, con somme nonzero opposte. Appare quindi fra due voci del medesimo gruppo con indici disgiunti; ogni collisione così recuperata è a sua volta davvero una dipendenza in F₃ (si può cambiare il segno di tutta una metà). Per dipendenze di al più 3 basta una somma nulla. Il codice elimina i soprainsemi di altri circuiti. Si ottengono `919,918,1064` circuiti rispettivamente. Le unioni di circuito dei primi due modi lasciano 13.786 sottoinsiemi da sei; dopo il terzo modo restano esattamente **2.137** candidati da verificare.

**Verifica aritmetica sui candidati.**

* In **1** caso un rango di modo è pieno (6) verificato mediante un minore nonzero modulo 101. È già una barriera algebrica su Q.
* In **2.077** casi due modi hanno dimensione 5 e, dopo proiezione su basi di coordinate di quei modi, c'è una contrazione invertibile del terzo modo per la quale due slice normalizzate non commutano. Se il tensore avesse rango ≤5, la dimensione piena nei due modi renderebbe le due matrici di fattori invertibili e le slice, normalizzate alla contrazione scelta, simultaneamente coniugate a diagonali. La noncommutazione è certificata modulo 101, con la contrazione invertibile modulo 101; quindi è vera su Q e su tutte le estensioni. Gli indici del minore/proiezione, la contrazione e la voce di commutatore sono nel file riscontri.
* In **56** casi due modi hanno dimensione 5 ma la matrice di slice generica è **identicamente singolare**; una fattorizzazione di rango 5 con quei due modi pieni avrebbe una contrazione invertibile sopra un campo infinito. Per provare l'identità, Cauchy–Binet espande `det(Aᵀ diag(L_0,…,L_5) B)` in al più sei prodotti di cinque forme lineari. Il coefficiente di ciascuno è il prodotto dei due determinanti di righe selezionate, ricostruito esattamente. Le somme di coefficienti sono zero come polinomio, non solo su qualche punto.
* Negli **ultimi 3**, il rango di un modo è 5 e c'è una relazione unica sui sei fattori con **tre** coefficienti attivi. Per rango 5 il sottospazio delle slice (dimensione 5, per indipendenza dei prodotti negli altri modi) dovrebbe essere generato da matrici di rango uno. I coefficienti attivi sono in un piano di dimensione 2. Proiettiamo i due altri modi in modo da annullare tutti i termini inerti; partizioni diverse forniscono diverse proiezioni, ma conservano rango ≤1. Due minori di ordine 2 sulle matrici proiettate impongono `2λ²+2λμ=0` e `−λμ=0` sul piano attivo. Forzano `λ=0` in ogni estensione di Q, non soltanto sui punti razionali. Ogni matrice di rango uno ha quindi componente attiva su **una sola linea** e non può generare il piano richiesto. Le proiezioni e i minori sono calcolati in frazioni esatte.

C'è anche una famiglia separata a **sette** termini: unioni di un circuito esatto di lunghezza 2 o 3 per asse, con unione di taglia al più sette. I suoi 1.452 casi sono chiusi su **Q**, non si dichiara esaustività su tutti i 7-sottoinsiemi. Il conteggio nel test è 1.205 commutatori, 225 determinanti nulli, 16 ostruzioni razionali da proiezioni che non lasciano matrici di rango uno fuori dai coefficienti inerti (modulo primi), e 6 piani attivi chiusi da quadratiche esatte. La variante mod p dice ciò che è necessario per un rank-one **razionale**, perché se ne può normalizzare primitivamente la parte attiva per ridurla; non si ipotizza la stessa conclusione su tutti i campi algebrici.

## 2. Compressione delle forme, conservando il seed

Una passeggiata flip intera esatta con trasvezioni di parametro ±1/±2 è stata fatta a larghezza 45, profondità 7, con valori assoluti dei coefficienti ≤4. Nella variante che preserva l'insieme dei 47 prodotti binari, sono esaminati 4.735 stati distinti nel limite scelto: il numero di prodotti rimane 50 e si passa da 486 a **481** occorrenze scalari. Nella variante senza vincolo di seed si raggiungono 478 occorrenze in 7.196 stati, senza calare il rango. È ricerca a fascio **non esaustiva** del flip graph e non un lower bound sugli altri cammini.

Il consegnabile `at50_integer_retained_sparse_factors.json` è riordinato in modo che i **primi 47** termini riducano allo snapshot ufficiale nell'ordine originario, e gli ultimi tre siano invisibili in F₂. Ha soltanto coefficienti `−2,−1,0,1,2`; il verificatore C++ del progetto conta 4.096 equazioni, 0 violazioni e tre controlli con blocchi non commutativi, 481 occorrenze, denominatore 1. Il formato ASCII non compresso `FMMQ1` ha SHA-256 `6f71e183cca8083ca82a54ab112c83f882838ec22d848ef28fa0dd9ed48f7aba`.

`at50_integer_retained_sparse_circuit.json` fornisce un DAG con **212 addizioni/sottrazioni**: 57 per i fattori di A, 55 per B, 100 per il decoder dei 50 prodotti. Ogni gate è una somma di due segnali con segni ±1. Anche un raddoppio è contato come gate; nessuna moltiplicazione scalare nascosta. Ricreando i vettori di coefficienti nel DAG si verificano **tutte** le 50+50+16 forme intere, e ciò preserva i prodotti non commutativi. Il circuito diretto senza condivisione delle somme, contando i raddoppi, usava 386 operazioni per la stessa variante; sull'algoritmo originale di F01 il medesimo metodo dà 215 anziché 394. Non confrontare 212 come se fosse più basso delle varianti note di rango49 senza vincoli sul seed.

## Riproduzione

```sh
clang++ -O3 -std=c++17 ternary_circuits.cpp -o ternary_circuits.run
python3 -B -c 'import json; [print(*[x for f in t for x in f]) for t in json.load(open("at50_integer_factors.json"))["terms"]]' | ./ternary_circuits.run | cmp - at50_ternary_circuits_le6.txt
python3 -B exhaustive_six_term_surgery.py
python3 -B close_six_local_subsets.py at50_all_six_local_judgments.json at50_all_six_final.json
python3 -B local_subset_surgery.py
python3 -B finish_local_subset_surgery.py
python3 -B close_six_local_subsets.py
python3 -B integer_flip_walk.py retained
python3 -B integer_addition_circuit.py at50_flip_retained_result.json 40
python3 -B finalize_at50_sparse.py
./audit_user_fmm_verifier.run at50_integer_retained_sparse_FMMQ1.txt.gz
```

Il passo successivo di natura diversa è esplorare deformazioni del lift intero che alterino più di sei prodotti alla volta, o cercare un ancoraggio rank47 diverso che accetti due correzioni dense. Rifare la stessa chirurgia da sei sullo stesso schema non può produrre il rango49.
