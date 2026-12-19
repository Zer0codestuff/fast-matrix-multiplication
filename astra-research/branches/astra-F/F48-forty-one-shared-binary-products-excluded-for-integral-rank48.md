# FMM-F48. Fino a sei rimozioni: almeno 41 prodotti binari condivisi escludono un lift a rango48

**Risultato:** nessun algoritmo a 48 prodotti su Z o Z₍₂₎ che riduca a una decomposizione con almeno 41 prodotti, contati con le loro molteplicità, comuni con AT47, KM47, C3, C4 o C5. È un'esclusione condizionata alla vicinanza binaria a questi seed. Il rango 48 integrale senza vincoli non è deciso.

Per rimozioni fino a cinque si usa F47. A sei rimozioni ricostruiamo tutti i tipi di sottospazi di relazioni non diagonali, usando l'insieme dei circuiti (somme XOR nulle) presenti in almeno un modo. Due rimozioni sono dello stesso tipo se le tre relazioni si identificano dopo permutazione simultanea degli indici e permutazione dei modi. Sono **45** tipi, oltre al tipo completamente indipendente già coperto dal lemma diagonale. Selezioniamo C di rango nativo massimo: 6 per 26 tipi, 5 per 19. Tutti i 63 sottoinsiemi dei sei dyad vecchi in ogni pencil sono verificati direttamente; nessuna combinazione non singola è rank-one o zero. Se una marginale candidata fosse di dimensione 7, i sette dyad opposti sarebbero singolarmente nelle fette del bersaglio. Se il modo nativo è pieno, devono quindi essere vecchi e vi è una coppia fondibile. Se il modo nativo è deficiente, i soli rank-one che vi appartengono sono vecchi singoli e non generano lo spazio delle fette: lo span dei coefficienti non è coordinato, dato che tutti e sei i fattori vecchi sono nonnulli e lo span ha dimensione <6. Resta in tutti i casi non fondibili un chart 6³, che fissa lo spazio dei fattori vecchi e comprende ogni singola possibile estensione del marginale.

## Enumerazione delle classi di dyad nello spazio quoziente

Sia W lo spazio delle fette native e H lo span dei sette dyad A⊗B della decomposizione candidata. Si ha W⊆H, e i fattori C si ottengono risolvendo le equazioni lineari delle fette una volta scelti i dyad.

- Se dim W=6, H/W ha dimensione 0 o 1. Nel caso 0 i dyad sono originali e si fondono. Nel caso 1, fuori da W devono comparire almeno due dyad nello stesso coset (l'unica relazione sui fattori C non può avere supporto uno perché i fattori non sono nulli). Enumeriamo tutte le differenze rank-one o rank-two in W e le rispettive esatte separazioni in dyad. Per una differenza rank2, le due componenti devono stare nei due span marginali della matrice di rango due; per una differenza rank1, si condivide un fattore uguale a quello di tale matrice. Si ricostruiscono tutti i bucket dei coset possibili e si selezionano sette dyad indipendenti che generino W.
- Se dim W=5, H/W ha dimensione ≤2. Il caso 0 non può generare W, che contiene al più tre dyad rank-one. Per un coset nonzero (dimensione quoziente 1), si enumerano le multicollezioni di sette dyad di rango congiunto sei, quindi il kernel unidimensionale delle fette lascia un fattore C arbitrario, enumerato in F₂⁶. Per due dimensioni quoziente occorrono sette dyad distinti e indipendenti. Almeno un coset del piano contiene due dyad (in W ci sono al più tre dyad, e tre coset con un solo dyad darebbero al più sei in totale). Ogni piano utile si trova quindi partendo da un bucket non singolo e aggiungendo un altro bucket. In ciascun piano si provano i set di sette dyad disponibili e si risolvono univocamente i fattori C.

Il grafo dei flip locali è poi esplorato a partire da tutti gli split. Esito:

| Rango C nativo | Tipi | Decomposizioni in 6³ | Max distanza allo split | Fuori componenti |
|---|---:|---:|---:|---:|
| 6 | 26 | 18.227 | 5 | 0 |
| 5 | 19 | 15.599 | 7 | 0 |

Il percorso da uno split si reimmerge nello spazio ambientale fissando i vecchi fattori della parte sostituita e mantenendo i prodotti non rimossi. F42 esclude ogni endpoint, non solo il rappresentante locale. Per verifica incrociata, i due algoritmi a bucket riproducono esattamente tutti i conteggi della precedente enumerazione C++ su 5³.

Replay:
    python3 -B class-seeds/arbitrary-single/seed_removal_types.py 6
    python3 -B class-seeds/arbitrary-single/dependent_full_axis_bucket.py 6
    python3 -B class-seeds/arbitrary-single/dependent_codim1_axis_bucket.py 6
