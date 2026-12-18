# D04 — Wells 313: minimo esatto del difetto 3-adico sotto cambi globali di base

Per il **preciso** schema Wells 313 di ⟨7,7,9⟩ su Z[1/3], qualunque scelta di tre basi sugli indici condivisi (anche basi razionali con determinanti non unità a 3), più qualunque riscalatura interna dei fattori con prodotto 1, lascia **almeno 38 termini non 3-integrali**. Inoltre la **somma dei deficit 3-adici** dei termini resta **almeno 48**. Entrambe le soglie sono raggiunte dallo schema di partenza: 28 termini a deficit 1, dieci a deficit 2, gli altri 275 a deficit 0. Se si cerca una base con soli denominatori 1 e 3, occorre invece lasciare almeno 48 termini non 3-integrali. Se si rimane a 38 termini non integrali, in almeno 10 di questi occorre un denominatore divisibile per 9. Nessun cambiamento del rango e nessuna esclusione di altri schemi o di trasformazioni che sostituiscano davvero i termini.

## Definizione e invariante

Per un prodotto tensoriale nonzero K_i = U_i ⊗ V_i ⊗ W_i, con il peso eventualmente già assorbito in una gamba, sia v_i il minimo della valutazione v₃ dei suoi coefficienti. Equivale alla somma dei minimi nelle tre gambe. Il termine è 3-integrale se v_i≥0, e ha deficit δ_i=max(0,−v_i). Il valore v_i non cambia se si spostano scalari fra gambe con prodotto 1.

I blocchi dei coefficienti U,V,W hanno forma m×n,n×p,p×m per la convenzione di traccia. Sotto i tre cambi globali di base, ammettendo anche Q₃, subiscono trasformazioni della forma U↦P U Q⁻¹, V↦Q V R⁻¹, W↦R W P⁻¹ (nomi o trasposizioni delle basi si possono assorbire in P,Q,R). Un ciclo U_x V_y W_z si trasforma quindi per coniugio da P. Per due termini i,j, permutare tra loro le due V e/o le due W; chiamare

    A = U_i V_{a(i)} W_{b(i)},   B = U_j V_{a(j)} W_{b(j)}.

Le due contrazioni ammesse sono tr(AB) oppure tr(A) tr(B). Ognuna è invariante e, se si espande per coordinate, usa ogni gamba del termine i e del termine j esattamente una volta. Pertanto si tratta di una somma intera di prodotti di un coefficiente di K_i e di uno di K_j, anche quando si riscalano internamente le gambe. Vale v₃(c)≥v_i+v_j per ciascuna contrazione c. Se v₃(c)=-e<0, almeno un termine è non 3-integrale e δ_i+δ_j≥e.

## Certificato e ottimalità

Il file gauge_weighted_matching_result.json dà **38 coppie a indici disgiunti**, 28 con v₃(c)=−1 e 10 con v₃(c)=−2. Il verificatore puro Python calcola direttamente sui fattori razionali le 27 tracce connesse e le 11 separate; non prende per buono il risultato del matching, né usa NumPy. Le 38 coppie coprono 76 prodotti distinti; si possono quindi sommare le disuguaglianze sui deficit e contare una non integralità per coppia. La realizzazione iniziale raggiunge entrambi i limiti.

Ulteriore conseguenza precisa: **se si realizzano proprio 38 termini non integrali**, ogni coppia deve contenere un solo termine non integrale e nessun termine esterno alle coppie può esserlo; dunque ognuna delle 10 coppie a e=2 attribuisce ad un diverso termine deficit ≥2. Questo argomento vale anche se, altrove, si permettono potenze di 3 maggiori. In un gauge con tutti i deficit ≤1 serve invece una non integralità per ciascuna unità di deficit, quindi almeno 48 termini.

Il teorema riguarda l'intera orbita matriciale di **questi fattori**, non soltanto un insieme finito di basi o sole riscalature diagonalizzanti. È complementare a D01–D03, che riguardano il cambio effettivo delle direzioni dei fattori. Non confronta la somma delle addizioni e non è un lower bound per il rango intero del tensore. Un precedente metodologico utile è la [sezione 4 del preprint sui completamenti mod 4](https://proofxiv.org/papers/e30bb664-4af4-4072-98ca-7b84c02e631a): lì alcune misure 2-adiche per altri schemi tramite ricerca di basi erano esplicitamente euristiche, mentre qui le contrazioni danno il minimo certificato per questo schema e per il primo 3.

Per replicare: python3 -B verify_gauge_weighted.py. Dati di partenza: ../../../.local/ref/matmul/7x7x9_m313_Q.json, SHA-256 4bdc625fef884f2482ab077787e9ebb4f5cba2eee77f1631fd43a18e9d92ef9a, [artefatto primario](https://github.com/paradigma-inc/matmul/blob/64a363965b91d48f08ff06a4f8d22a6feb3768c1/7x7x9_m313_Q.json).
