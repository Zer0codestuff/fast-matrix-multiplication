# FMM-F24. Per uscire dal residuo 8×8×8 liberando pochi ancoraggi servono almeno quattro cambi

Per il residuo DPS 201 in F2, proiettiamo i 32 prodotti congelati separatamente sui tre quozienti mod i relativi spazi 8D del residuo. In ciascun modo vediamo **otto vettori di base**, ciascuno usato quattro volte. I 32 prodotti sono 32 triple distinte di etichette; nessuna coppia di prodotti condivide due etichette. La base è stata verificata con rango esatto 8.

## Sostituzione che conserva il costo

Se un termine aggiunto ha vettori fuori dagli span nativi in due modalità, aggiungerlo al tendore accresce il rango di uno: una forma lineare annulla lo span originale nella prima modalità e legge 1 sul vettore aggiunto; la relativa contrazione del tensore è nonzero. Si sceglie un prodotto attivo di un'ipotetica decomposizione, si proietta uccidendolo e lasciando intatto lo span originale, poi nella seconda modalità si proietta per uccidere il vettore aggiunto, lasciando intatto anche lo span nativo. Il tensore originale resta con un prodotto di meno. Nel quoziente di etichette due vertici privati in un termine sono esattamente un certificato di tale condizione rispetto agli altri termini rilasciati.

Questo peeling termina completamente per tutte le 32, 496 e 4.960 scelte rispettivamente a uno, due e tre rilasci. Quindi un algoritmo binario a 48 termini che mantiene almeno 29 dei 32 congelati dà un rango ≤16 dello stesso residuo 8×8×8, non una scappatoia. Per grado 4, il peeling chiude 35.600 delle 35.960 scelte.

## I 360 nuclei di quattro e tre classi residue

Dei 360 nuclei che il peeling non chiude, 72 hanno profilo di dimensioni (2,2,4): in una modalità le quattro proiezioni di etichetta sono indipendenti. Le quattro contrazioni su quelle coordinate danno quattro matrici rank1 indipendenti, perché le coppie delle altre due etichette sono distinte. Si possono uccidere **quattro** termini di qualsiasi fattorizzazione nella prima modalità, scegliendo direzioni con proiezione indipendente. Nelle altre due modalità le etichette formano il quadrato bipartito 2×2; si assegna a ciascun lato del quadrato un vertice diverso su cui uccidere il corrispondente prodotto rilasciato. Le altre proiezioni lasciano intatto il tensore 8-cubo. Dunque questi 72 casi danno ancora additività.

Restano 288 nuclei di tipo (2,3,3), **non dimostrati additivi o non-additivi**. Tutti i 192 automorfismi binari ambientali di F12 permutano anche i 32 prodotti congelati individualmente. Esattamente tre orbite da 96: rappresentanti (0,1,20,28), (0,1,20,42), (0,1,28,42), indici ambientali originali 0-based. Queste sono le tre fibre rank20 in cui rilassare quattro ancoraggi può essere diverso dal problema rank16 precedente. La scelta dei rappresentanti trasferisce le ostruzioni binarie; non si afferma che le isotopie binarie si sollevino tutte su Z.

Replay e dati:
```sh
python3 -B rank48-public/residual_frozen_anchor_quotient_peeling.py 4x4x4_48_201 5
```
`rank48-public/4x4x4_48_201_frozen_anchor_peeling_upto5.json` contiene le etichette e l'enumerazione; `*_anchor_release4_orbit_candidates.json` registra le tre orbite.

**Ulteriore riduzione verificata:** se si ammettono le permutazioni dei modi, con trasposizione di tutti e tre i fattori per le permutazioni dispari, ognuna ha 192 trasporti ambientali che preservano il residuo binario e i 32 prodotti congelati. I 288 casi si uniscono quindi in **una sola orbita binaria**, rappresentante (0,1,20,28), come certificato da `residual_mode_permutation_transports.py` e `*_ambient_mode_permutation_transports.json`. La fibra compressa corrispondente è 11×11×10, bersaglio rank20. Le prove a limite non contano come esclusioni.
