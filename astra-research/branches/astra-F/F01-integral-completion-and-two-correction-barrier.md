# FMM-F01. Completamento intero dell'esatto AlphaTensor-47, e barriera a due correzioni in una famiglia

**Stato.** Schemi e certificati locali, niente Flywheel. Due risultati distinti: un **completamento di rango 50 su Z** dell'esatta decomposizione binaria pubblicata, e un'esclusione **ristretta** di completamenti a rango 49 già mod 4. Il rango 50 **non** migliora il rango 49 classico di Strassen² per 4×4 su Z; conserva precisamente la specializzazione binaria rank-47. Non dichiariamo di avere escluso rango 49 con lo stesso seed e direzioni arbitrarie, né rango 48 o 49 per il tensore senza ancoraggio al seed. Non rivendichiamo priorità senza ulteriore audit delle fonti.

## Fonti e convenzioni

Il seed è `4,4,4` dal file pubblico [`factorizations_f2.npz` di AlphaTensor](https://github.com/google-deepmind/alphatensor/blob/main/algorithms/factorizations_f2.npz), SHA-256 `70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da`; fonte primaria [Fawzi et al.](https://www.nature.com/articles/s41586-022-05172-4). Il [risultato pubblico sulle ostruzioni mod 4](https://proofxiv.org/papers/e30bb664-4af4-4072-98ca-7b84c02e631a) esclude già una correzione extra, persino se rilassata a una slice arbitraria: qui il caso base rank47 è un controllo, non un nuovo risultato. L'ostruzione raggruppata del progetto utente `fmm/obstruction/README.md` riguarda invece il diverso schema di 9×9 da 482–486 prodotti; non viene ricopiata o generalizzata da questo calcolo.

Ordine triplo in traccia: `A(i,j), B(j,k), C(k,i)`; Brent con indici row-major. Ogni maschera di un fattore usa bit j per coordinata j. Si rispettano i prodotti ordinati anche su blocchi non commutativi. Il seed verifica tutte le 4.096 equazioni mod 2. Il suo Jacobiano binario J ha rango 2.117 e il carry `R=(F(seed)-T)/2 mod 2` ha peso 396. `at47_simple_dual.json` ha un certificato esplicito di peso 201 per il solo non-lift noto: annulla tutte le colonne di J e valuta R a 1.

## 1. Completamento intero esplicito

`at50_integer_factors.json` e `at50_integer_FMMQ1.txt.gz` sono due rappresentazioni del medesimo schema su Z, coefficienti solo `−2,−1,0,1,2`. I primi 47 termini, **in ordine**, riducono esattamente al seed affinché non si scambi una classe binaria differente per il completamento desiderato. Gli ultimi tre sono prodotti nonzero su Z con un fattore tutto pari, quindi svaniscono modulo 2. Tutte le 4.096 equazioni tengono esattamente nel verificatore standard-library; il verificatore C++ preesistente del progetto ricontrolla il file FMMQ1 con denominatore 1, 486 nonzero e tre prove con blocchi non commutativi, senza errore. SHA-256 del formato ASCII non compresso `c913f4fb7dae0937d26a88be89cd84ef4e742897b27317daa68400d491ac711e`.

**Come viene costruito.** Inizialmente si cerca `R∈im J+span correzioni` mod 4 aggiungendo tre semplici tensori binari, maschere `(544,128,33792)`, `(48,2048,1056)`, `(1040,11266,1056)`. In `at47_rank3_completion_candidate.json` sono salvate anche le correzioni tangenti degli altri 47 termini. L'atto di moltiplicare il primo fattore aggiunto per 2 determina la loro versione mod 4. Il rappresentante così ottenuto non sale direttamente a mod 8 (test in `at50_displayed_mod8_test.json`, duale di peso 179). Non concludiamo da quel fallimento che la famiglia non salga.

Il tema binario di 50 prodotti ha Jacobiano di rango 2.159, kernel 241. Le simmetrie per riscalamenti unitari per termine e cambi di base vicini all'identità sugli indici condivisi generano 145 direzioni; si possono togliere perché ogni volta preservano il tensor e cambiano il primo bit soltanto di quella direzione di gauge. Restano 96 parametri effettivi per i rappresentanti mod 4. I vincoli di lift a mod 8 sono polinomi quadratici nelle variazioni del kernel, per espansione `(base+2v)` divisa per 4; ogni differenza fra somma di bit e somma intera è un termine multiplo di 4 e cade nel Jacobiano alla successiva precisione. Proiettare modulo i termini quadratici dà 83 vincoli lineari indipendenti. La sostituzione lascia 13 parametri e due vincoli; la costante è zero, quindi la particolare soluzione dà un vero lift mod 8. `climb_precision.py` modifica poi la penultima cifra quando necessario; da precisione `2^t` con `t≥3` questo problema di lookback è lineare perché il quadrato della variazione `2^(t−1)` svanisce modulo `2^(t+1)`. La salita è stata controllata fino a `2^18`; la prova su Z non dipende da inferire un limite p-adico: **si prendono i rappresentanti firmati mod 8 del lift mod 16 e si verifica su Z esattamente**.

## 2. Due prodotti extra esclusi in una famiglia grande, non universale

In un ipotetico completamento a 49 fattori, ancoriamo i primi 47 termini al seed modulo 2 e richiediamo che i due extra siano zero come tensori modulo 2. Dopo divisione dell'equazione di carry per due, ogni termine extra contribuisce un singolo tensore di rango uno su F₂, oppure zero; se ha almeno due fattori pari non contribuisce nulla modulo 4. Cerchiamo `R + q1 + q2 ∈ im J`. La restrizione qui è: **ciascuno dei due q nonzero deve avere almeno una delle sue tre direzioni scelta nella lista d'asse**. Questa è l'unione delle direzioni native in quell'asse e di tutte le coordinate binarie nonzero di peso di Hamming ≤2. Le direzioni degli altri due assi sono arbitrarie. Le due scelte taggate possono stare nello stesso asse o in assi diversi. Le liste hanno **167,167,165** elementi, **499** totali.

1. Per ogni coppia taggata rilassiamo i due semplici tensori a due slice arbitrarie: una direzione fissata e una matrice arbitraria sulle altre due direzioni. Usiamo 512 funzionali esatti nel duale di J, ottenuti comprimendo il quoziente; la compressione **può avere falsi superstiti ma non falsi scarti**. Le **124.750** coppie con ripetizione si dividono per assi `(00,01,02,11,12,22)` in `(14028,27889,27555,14028,27555,13695)`. Ne restano 30, distribuite `(0,3,12,0,12,3)`; tutte e 30 sono davvero risolvibili come due slice nel quoziente pieno. Nessuna coppia della stessa direzione (che includerebbe il caso con correzione zero) sopravvive.
2. Per ogni coppia residua, fissiamo in due modi una slice come arbitraria e proiettiamo via il suo spazio. Per l'altra slice enumeriamo **tutte** le 65.535 scelte nonzero della sua prima direzione libera; per ognuna le equazioni nella direzione libera rimanente sono lineari su F₂. Un'ulteriore compressione a 64 equazioni può lasciare soltanto falsi candidati, che non vengono contati come successi. Il programma enumera tutte le particolari e nullspace affini, non soltanto un rappresentante per direzione fissata.
3. Due enumeratori indipendenti coincidono sui **1.152 candidati compressi** totali (enumerazione di colonne nel primo contro enumerazione della direzione trasposta e riduzione delle righe nel secondo). Per ogni coppia si ricostruiscono i sindromi esatti `J`-quoziente dei candidati di ciascun lato e si cerca una coppia che sommi a R. **Zero** coppie compatibili. Il fatto che le 30 slice siano risolvibili rende la distinzione rango-uno/slice effettiva, non semantica.

Perciò il costo di completamento vincolato in questa famiglia è **esattamente tre** prodotti extra: il limite inferiore è mod 4, il certificato positivo vale addirittura su Z e i suoi tre extra mod 4 usano direzioni della famiglia. Il risultato non dice che un completamento con due extra dalle direzioni più dense sia impossibile.

## Riproduzione e file

Tutto nella cartella di ramo. `python3 -B verify_fmm_f01_completion.py` verifica il rank50 mod4 e ricontrolla il certificato rank47 con lettura standard-library del NPY senza pickle. `python3 -B finalize_at50_integer.py` estrae e verifica il rank50 intero; non serve rigenerare la salita per verificare le 4.096 equazioni del file consegna. Per un controllo indipendente dell'export, il verificatore C++ già nel progetto è `../../../verify.cpp`:

```sh
clang++ -O3 -std=c++17 -Wall -Wextra -Werror ../../../verify.cpp -lz -o audit_user_fmm_verifier.run
./audit_user_fmm_verifier.run at50_integer_FMMQ1.txt.gz
```

Replay della barriera (NumPy solo per leggere l'NPZ ufficiale, nessun download necessario perché è salvato):

```sh
clang++ -O3 -std=c++17 check_slice_pairs.cpp -o check_slice_pairs.run
clang++ -O3 -std=c++17 check_rankone_rescue.cpp -o check_rankone_rescue.run
clang++ -O3 -std=c++17 check_rankone_rescue_transposed.cpp -o check_rankone_rescue_transposed.run
python3 -B prepare_slice_pairs.py --wide
./check_slice_pairs.run at47_two_slice_wide.bin | cmp - at47_two_slice_wide_results.txt
python3 -B prepare_rankone_rescue.py wide
./check_rankone_rescue.run at47_rankone_rescue_wide.bin | cmp - at47_rankone_rescue_wide_results.txt
./check_rankone_rescue_transposed.run at47_rankone_rescue_wide.bin 2>/dev/null | cmp - at47_rankone_transposed_wide_results.txt
python3 -B compare_rankone_enumerations.py
python3 -B verify_rankone_pair_compatibility.py wide | cmp - at47_rankone_compatibility_wide.json
```

La prima enumerazione può richiedere decine di secondi. I file `at47_two_slice_wide.json` e `at47_rankone_rescue_wide.json` contengono hash e metadati deterministici del quoziente. `find_rank3_completion.py`, `reduce_quadratic.py` e `climb_precision.py` documentano e riproducono il cammino positivo. Prossima pista: cercare una riduzione intera nel flip graph attorno all'algoritmo ottenuto o estendere il certificato alle direzioni non native di peso più alto; non chiamare il rank50 un record di moltiplicazione 4×4 su Z.
