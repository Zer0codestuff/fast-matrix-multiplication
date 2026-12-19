# C-FMM-78 · Coalescenza centrale forzata e nuovi supporti per completamenti rank22

Dopo i 36 shear C74, non basta continuare la stessa orbita elementare. Si forza una nuova coincidenza di direzione centrale prima di cambiare lo span esterno.

Siano i,j due prodotti con un fattore esterno comune, e siano i loro fattori centrali Y_i,Y_j indipendenti. Se il fattore centrale Y_k di un terzo prodotto giace nel loro piano con entrambi i coefficienti s,t nonzero, un cambio di base a due colonne può sostituire Y_j con Y_j+(s/t)Y_i, aggiustando al contempo il fattore esterno opposto. Questo preserva il tensore e lo span esterno originale; il nuovo Y_j è però allineato a Y_k. Un secondo cambio di base lungo questa coincidenza centrale preserva il tensore ma può cambiare davvero lo span esterno.

**Risultato esatto:** 85 ulteriori span in coordinate, distinti tra loro e dal blocco iniziale/a un solo shear. Tutti gli 85 HK11 sono verificati dopo serializzazione su ciascuno dei 144 coefficienti di 3×2×2. Non si presume inequivalenza sotto isotropia. Si classificano tutti i 3.060 chart della sezione rank-one, seguendo lo stesso audit C70. I due chart con presentazione inizialmente non lineare si risolvono fattorizzando prima un altro generatore; i certificati ricontati per i semi 8 e 9 sostituiscono le diagnosi provvisorie del primo gruppo.

Locus: 617 punti isolati, 120 rette con primo fattore fisso, 107 rette con terzo fattore fisso e una sola quadrica 2×2, sommati per seme. Nove semi restano con massimo due vecchi termini attivi nella nuova colonna; 75 permettono tre (dunque veri circuiti a quattro colonne, assenti nei 39 semi precedenti); un seme permette quattro. Abbiamo quindi semi proiettati esatti di una nuova famiglia che la chiusura C74 non copre. Questi sono semi HK11 più il certificato della geometria di estensione, **non** formule 22 per 3×3. I pilot dei blocchi misti sono separati (C79) e il pilot 9+4 è puramente numerico (C77).

**Riproduzione:** fmm_involution_hk_coalescence.py → C-FMM-78-HK-coalescence-exact-seeds.json; fmm_involution_hk_sheared_segre.py su quei semi → C-FMM-78-HK-coalescence-segre-{0,1,repaired}.json; per repaired usare inizio 8, 2 casi.
