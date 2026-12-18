# A53–A54. Almeno 33 flip per l'integralità dal certificato A33

Per ciascuno dei 36 prodotti del certificato A33 con polo al primo 3, prendere il tensore del prodotto interamente, moltiplicarlo per 9 e ridurre mod 9. È la sua parte principale in forma finita; i 277 prodotti integrali al 3 hanno residuo nullo. Non si presume che i passi intermedi non abbiano poli di ordine superiore a 2.

Numerare le posizioni originali dei prodotti. Tracciare un grafo con uno spigolo fra le due posizioni usate da ogni flip elementare. La somma tensoriale dei prodotti in ogni componente finale coincide con quella dei corrispondenti prodotti iniziali, perché ogni flip conserva la somma delle due posizioni che tocca. Se l'algoritmo finale è integrale termine per termine a 3, la somma dei residui dei prodotti iniziali in ciascun componente deve quindi essere zero mod 9.

Il censimento esatto trova **solo sette sottoinsiemi non vuoti a somma zero**. Sono precisamente le unioni dei seguenti tre blocchi (indici zero-based):
- 10: 3,49,65,71,96,97,131,202,278,283;
- 11: 47,54,110,146,158,183,201,253,260,286,291;
- 15: 10,22,30,117,128,140,147,181,192,200,222,255,270,287,306.

Di conseguenza ci sono al massimo tre componenti finali contenenti un prodotto inizialmente con polo. Per connettere 36 vertici in al massimo tre componenti servono almeno **33** spigoli; eventuali altri prodotti integrali usati come intermediari possono soltanto aumentare il minimo. Vale anche per sequenze che cambiano tutti e tre gli span proiettati, senza limitare la magnitudine dei coefficienti dei singoli flip. **Non** si applica direttamente a una mossa plus, a una sostituzione di più di due prodotti o a un algoritmo iniziale diverso.

## Verifiche indipendenti

1. A53 separa i nove poli di ordine 2 e i 27 poli di ordine 1. Enumera 12 chiusure binarie al livello mod 3 dei poli di ordine 2 e solleva il riporto tramite il nucleo F₃ dei 27 termini. Il nucleo ha dimensione 2; 10 dei 12 riporti non hanno soluzione. I coefficienti binari residui danno i sette blocchi.
2. A54 non separa gli ordini. Seleziona 33 vere coordinate tensoriali che generano **tutte** le 21.734 coordinate non nulle come righe su Z/9, con verifica esatta dopo i pivot unitari e quelli di ordine uno. Compara 2^18 + 2^18 somme di sottinsiemi direttamente mod 9. I sette sottoinsiemi coincidono termine per termine con A53.

Questa è una barriera sulla **distanza in flip** alla piena integralità, non prova che 33 passi bastino, non esclude passare da 36 a 35 prodotti con polo, e non prova un limite inferiore di rango per la moltiplicazione. I blocchi globali non coincidono con i pacchetti da contatti di D.

Artefatti: `FMM-A53-principal-partition-floor.json`, `FMM-A54-coordinate-audit.json`, `FMM-A54-principal-mitm-zero.json`.
