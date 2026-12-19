# FMM-F40. Una contrazione rank-uno ha supporto 1 oppure almeno 5 nella fibra hard-five

**Teorema (fibra fissata, non rango globale).** Per una decomposizione binaria candidata a 21 del residuo di F34 con esattamente i cinque ancoraggi `[0,1,2,20,28]` rilasciati, la contrazione esterna pura di rango uno in ciascuno dei tre modi ha supporto **1 oppure ≥5**. F39 dava il divieto del supporto 2; qui si escludono rigorosamente 3 e 4. Non è stato costruito o escluso un algoritmo intero a 48 in tutta la fibra.

## Sostituzione e fusione rispetto a due modi

Nel modo C del chart, poniamo (Q) la contrazione con l'ultimo covettore esterno; solo il vecchio addendo (G_2=a_0 ⊗  b_0 ⊗  c_0) contribuisce. Una configurazione con w addendi attivi ha

      Σᵢ aᵢ ⊗ bᵢ = a₀ ⊗ b₀. .

Tutti gli (a_i,b_i) sono nonnulli e le coppie sono distinte: una soluzione a 21 deve essere minima per F34. Le matrici di coordinate (A=(a_i)_{i=1}^w) e (B=(b_i)_{i=1}^w) nelle rispettive marginali sono rappresentate dagli spazi delle righe, sottospazi di (F₂ʷ). Enumeriamo questi sottospazi in una base canonica: (AB^t) deve avere rango 1, e dà esattamente (a_0,b_0) nelle coordinate astratte (unici su F₂). Quotientiamo solo per permutazione simultanea degli attivi. Per ciascun orbit representative, tutte le mappe dal marginale astratto al quoziente esterno F₂³ che portano (a_0,b_0) nelle rispettive etichette fissate sono enumerate affiancando tutti i possibili fattori C con contrazione pari a uno. Non si presume iniettività della mappa esterna: si presume e si usa iniettività della mappa dal marginale astratto allo spazio pieno, che segue dalla costruzione delle coordinate.

Per ogni profilo, cerchiamo sottospazi dei marginali astratti di A/B sui quali la mappa esterna è iniettiva; le relative direzioni complete si possono annullare imponendo una condizione lineare per ognuna delle corrispondenti direzioni esterne indipendenti. Scambiamo G₂ sul lato dei candidati e raggruppiamo i (w+1) termini nominati per coppia AB dopo questo quoziente. Una coppia nulla in un modo sparisce, una coppia ripetuta si fonde con fattore C pari alla somma. Se rimangono g gruppi, si risparmiano almeno (s=w-g) dai 21 candidati originali (il costo del termine spostato è già compreso in g). Eventualmente imponiamo anche di annullare in C le somme C di alcuni gruppi, purché le loro etichette esterne siano indipendenti. Le somme sono veri fattori completi; l'indipendenza esterna basta a renderle annullabili senza modificare il nativo.

## Certificato matroide

Contraiamo d direzioni esterne complessive già richieste. Se i quattro addendi vecchi rimanenti sono indipendenti nell'unione contratta, ci basta rango almeno (9-s) dell'unione, usando come ground set quei quattro e i (21-w) candidati non nominati. Estendiamo infatti i quattro vecchi con altri (5-s) candidati. Le proiezioni così ottenute lasciano T intatto e lo esprimono con al più 16 prodotti, in contraddizione con F30.

Una deficienza esige sottospazi (U_A,U_B,U_C) che contengono le direzioni già richieste, con

     e_{cand}(U)+e_{old}(U)+Σₘ dim Uₘ− d ≤ 8−s .

Il tensore esterno dei candidati non nominati è esattamente la somma dei cinque vecchi e dei w nominati, indipendentemente dal quoziente astratto scelto per l'operazione. Nel quoziente per (U_A ⊗  U_B ⊗  U_C) esso deve essere somma di al più (8-s+d-Σₘ dim Uₘ-e_{old}) prodotti immagine. Escludiamo ciò con il limite delle contrazioni annullatrici e, se necessario, con membership esatta nei dizionari proiettati (meet-in-the-middle). Il limite per le contrazioni somma i ranghi su ogni sottospazio di covettori: ogni addendo visibile in quel sottospazio compare al più nella metà delle valutazioni.

## Risultati e replay in locale

- (w=3): 4 forme astratte, **5.592** profili canonici; tutti esclusi dal primo passaggio AB. Controllo distinto specializzato: 1.920 profili a lato comune e 4.096 profili a coppia ripetuta. Negli ultimi 128, il fattore B condiviso con il vecchio addendo uccide contemporaneamente il terzo candidato e il vecchio, rendendo uguali i B dei primi due, che hanno A già uguale e si fondono.
- (w=4): 18 forme astratte, **387.168** profili canonici, **386.208** esclusi con solo AB. Gli ultimi **960** sono tutti esclusi scegliendo anche direzioni C di gruppi fusi. I profili sono contati con normalizzazioni diverse nei due programmi per (w=3); l'esito concorda.
- I trasporti dei modi sono quelli di F39; non usano una simmetria globale del tensore nativo, solo un isomorfismo che ne preserva il rango.

```sh
python3 -B rank48-public/residual_release5_rank1_support3.py --all --pair
python3 -B rank48-public/residual_release5_rank1_short_abstract.py 3
python3 -B rank48-public/residual_release5_rank1_short_abstract.py 4
python3 -B rank48-public/residual_release5_rank1_short_abstract.py 4 --follow
```
