# FMM-F27. Distanza esatta dagli idempotenti come vincolo sugli otto termini inattivi

Per una slice leggera invertibile normalizzata a I, ogni altra matrice M della pencil è la somma di (1) una matrice diagonale in base A/B dei termini attivi iniziali, dunque un idempotente P, e (2) il contributo degli otto prodotti che non supportano la slice leggera. Il numero di questi ultimi attivi sulla forma di M è almeno la distanza di rango di M dall'insieme degli idempotenti. La distanza è la stessa per M e I+M.

**Formula verificata.** La distanza è 8 meno la massima dimensione di un sottospazio U per cui M(U) e (I+M)(U) hanno intersezione nulla. Infatti, se P coincide con M su U, la prima immagine è contenuta nell'immagine di P e la seconda nel suo kernel. Viceversa si possono estendere i due sottospazi disgiunti a due complementi, e il proiettore corrispondente coincide con M su U. Enumeriamo i sottospazi in forma RREF: il primo test positivo in ordine di dimensione decrescente certifica la distanza esatta. La partenza usa i due lower bound elementari ceil((rank(M)+rank(M+I)−8)/2) e ceil(rank(M(M+I))/2).

Per ciascuna delle 127 forme nonzero modulo la forma leggera, conteggi (distanza→numero):
- maschera 4: 0→24, 2→78, 3→6, 4→19;
- maschera 7: 0→14, 1→22, 2→42, 3→40, 4→9.

Ne segue in particolare che qualunque termine inattivo singolarmente su una forma separatrice della slice 4 rende la corrispondente contrazione necessariamente idempotente (non c’è distanza 1). È un nuovo taglio sui modelli di rank16, non un verdetto di fattorizzabilità. File di replay e risultati `rank48-public/residual_light_idempotent_distance_201.in` e `*.log`, eseguibile compilabile da `residual_light_idempotent_distance.cpp`.
