# C-FMM-263 · Classificazione esatta dei contatti nel ramo misto ciclico; un solo flip ulteriore non basta
 
Nel ramo C257 scegli contemporaneamente le tre prime coppie con `c=C1+C2`, usa `b=(1−t)B1+tB2` e, nelle tre coppie miste risultanti, applica lo stesso GL₂ secondo rotazione. Sulla coppia modello contenente p=(A,b,C) e q=(G,H,C), mantieni il nuovo prodotto `(A+uG, (1−uv)b+vH, C)` e il complemento `(−vA+(1−uv)G, −u b+H, C)`. Questa carta copre ogni rifattorizzazione rank2 della coppia, a meno di scambio delle due nuove colonne e riscalature: almeno una delle due nuove prime forme deve avere coefficiente nonzero su A. Il tensore resta esattamente M₃ in ogni punto.
 
In modo 0, i contatti proiettivi fra le 23 colonne sono **esattamente**:
 
| coppia | condizioni |
|---|---|
| (6,22) | sempre |
| (3,10) | u=0 |
| (9,13) | t=0, (u−1)v=1 |
| (10,18) | uv=1 |
| (13,14) | t=0, u=1 |
 
C260 calcola le 253 ideali dei minori 2×2 esattamente su ℚ e ricava le condizioni sopra, con le altre due gambe ottenute per rotazione. Non ci sono coppie parallele su due gambe e non c'è alcun triplo di forme parallele su una singola gamba. Il massimo **9 contatti contando i tre modi** è raggiunto solo da (t,u,v)=(0,0,−1) e (0,1,1); tutte le altre combinazioni risultano ≤6. L'audit delle decomposizioni ai due punti ha confermato separatamente l'identità M₃ e i tre minori Khatri–Rao 23×23 di determinante ±1. Sono semi rank23 di contatto superiore (il valore 9 non può diventare il valore 3 del seme iniziale con soli tre cambi lineari di gamba e permutazioni di prodotti).
 
**Una sola ulteriore rifattorizzazione GL₂ non crea una fusione 23→22 in tutto questo ramo continuo**, neppure sui complessi. Infatti le due colonne modificate sono indipendenti in entrambe le gambe non condivise, quindi non possono fondersi l'una con l'altra. Per fondere una nuova colonna con una terza immutata:
 
- se la terza ha già la stessa gamba condivisa, occorrerebbe un triplo proiettivo, assente;
- altrimenti, entrambe le sue altre gambe devono appartenere ai due piani della coppia prima del flip. C261 calcola esattamente i 105 sistemi (5 coppie possibili ×21 terze colonne) di appartenenza ai due piani, sommando le condizioni del contatto: il Gröbner è unitario per tutti (nessun luogo di appartenenza). La riduzione a una sola gamba iniziale è lecita perché il seme prima dell'ultimo flip è ciclico.
 
Non esclude due flip ulteriori, flip non coordinati prima della carta ciclica o ricompressioni simultanee maggiori. C262 classifica separatamente le appartenenze a **un solo** piano, per cercare nuove vie dopo due flip. C258 ha verificato anche le fusioni 3→2,4→3 ordinarie su 70 semi interi ad almeno sei contatti senza trovare un candidato.
