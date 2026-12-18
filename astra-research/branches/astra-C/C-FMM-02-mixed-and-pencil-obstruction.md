# C-FMM-02. Anche sorgenti miste Full/Mid non risolvono il problema esatto

C01 si rafforza: ammettere **sorgenti Mid**, anche di lunghezze tutte diverse, non basta in questo schema.

Sorgente j di forma Full/Mid di lunghezze (a_j,b_j), con (s_j=a_j+b_j-1); bersaglio i di forma Full/Mid di lunghezze (a'_i,b'_i), con (s'_i=a'_i+b'_i-1). Gli ingressi destri dei bersagli sono indipendenti, i primi ingressi possono essere una qualunque mappa lineare non nulla di uno stesso (A). Per il bersaglio richiediamo la concisione sul lato destro e su quello di uscita rispetto ad (A), come quando il primo ingresso di ogni bersaglio è lo stesso e senza troncamenti. Sorgenti che non ricevono alcun (A) si eliminano. Sia (R_S) il rango della mappa sorgente vista sul lato destro dopo (A) generico, e analogamente (R_T). Per ogni Full non nullo il rango è la seconda lunghezza; anche per Mid è così **per qualunque (A
e0)**. Infatti, detto (q) il primo esponente non nullo di (A), le (b_j) colonne del destro a partire da (a_j-1-q) danno, nei (b_j) coefficienti centrali, una matrice triangolare con diagonale non nulla. Quest'argomento non richiede un campo infinito.

Se (X_S,Y_S,X_T,Y_T) sono le dimensioni destra e d'uscita, per un encoder iniettivo e un decoder suriettivo la perdita di rango è al più ((X_S-X_T)+(Y_S-Y_T)). Quindi (X_T+Y_T-R_T≤X_S+Y_S-R_S). Per ciascuna primitiva Full o Mid il suo contributo a (X+Y-R) è precisamente (s). Consegue
[
       oxed{quad sum_i s'_i le sum_j s_jquad}
]
per una singola restrizione esatta di questi tipi, indipendentemente da quante primitive siano Mid. Per Pass con larghezze omogenee: stessa barriera (ρ≥r/(2-r)≥r^2), e stesso mancato guadagno subcubico a due fasi. La via di fuga **non** è aggiungere semplicemente Mid ai Full mantenendo questa forma: servirebbero primitive di genere diverso il cui rango sulla particolare sottovarietà del primo ingresso scenda, ammettere degenerazione o un altro schema.

## Raffinamento a=2, senza alcuno slack di dimensione

Fissare il medesimo (A=x+yz) (senza ricodifiche singolari del primo ingresso). Full di seconda lunghezza (b) è il blocco singolare di Kronecker ((b+1)	imes b), con unico indice minimo **sinistro b**; Mid ne è il trasposto a meno di permutazioni di coordinate, con unico indice minimo **destro b**. Una prova diretta senza fare affidamento sull'unicità della forma normale: per Full il kernel polinomiale sinistro è generato da ((y^b,-xy^{b-1},dots,(-x)^b)), omogeneo di grado b; il destro è nullo e per Mid avviene l'inverso. I vettori omogenei di grado d nel kernel sinistro del mutilinsieme Full hanno dimensione (sum_b max(0,d-b+1)), e analogamente per il destro e Mid. Le seconde differenze di questa funzione recuperano tutti i molteplicità dei b. Con ingressi destri e uscite di dimensioni uguali fra sorgente e bersaglio, encoder e decoder lineari sono invertibili e preservano queste dimensioni per ogni d. **Le liste delle lunghezze Full e Mid sono quindi separatamente invarianti.** Una deformazione di matita di questo tipo non è una ricodifica esatta anche quando il vincolo di rango generico da solo ammetterebbe uguaglianza.

Questo è un ostacolo sui packings di questo formato, non sul rango tensoriale generale. Non esclude una nuova finite identity ottenuta tramite degenerazione + interpolazione, né nuove primitive con zeri strutturati.
