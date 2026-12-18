# FMM-F18. I quattro rami puri restano in 4 sottospazi C non integralizzabili; i misti ne escono

Gli indici dei 16 termini del residuo DPS 201 si ripartiscono in quattro gruppi di 4:
`[3,12,14,15]`, `[1,7,8,11]`, `[0,4,10,13]`, `[2,5,6,9]`.
Ciascun gruppo ha quattro fattori C indipendenti e il suo (U_g) è il loro span razionale fisso. I coefficienti polinomiali di tutti i fattori C delle quattro curve di F17, dopo rimozione dei fattori scalari razionali, giacciono nei (U_g) assegnati: verifica esatta, non per valutazione in alcuni punti.

Con (L_g=U_g\cap\mathbb{Z}^8), le riduzioni dei quattro reticoli saturi sono tutte annullate dalle forme binarie 32 e 128. Ma le tre slice del residuo rispetto a 32, 128 e 160 hanno **rango 4**. Ne segue che nessuna decomposizione intera, di qualunque rango, può avere tutti i suoi C in \(\bigcup_g U_g\). Più precisamente, la proiezione sui due annullatori ha rango tensoriale binario 8 (F11): almeno otto C di una fattorizzazione intera devono lasciare quell'unione. Vale nelle coordinate di F08; non è un’ostruzione a schemi che muovono liberamente C né al rango globale dell’algoritmo.

C'è anche un'ostruzione indipendente alle isotopie comuni di una qualsiasi delle quattro curve: ogni curva mantiene **esattamente** quattro degli originali prodotti rank1 del residuo, gruppi costanti diversi e disgiunti da una curva all'altra. Per ciascuna curva i quattro prodotti costanti si accoppiano a quattro diversi prodotti interi congelati con i testimoni di traccia di F07 identicamente pari a (1/2). Ogni coppia disgiunta obbliga almeno un prodotto non intero dopo qualunque isotopia comune.

## Onde miste di secondo ordine

La carta formale verificata di F15/F17 ha la proprietà che, riducendo termine per termine le coordinate C modulo (U_g), i quattro coefficienti puri quadratici sono nulli. Ciascuno dei **sei** coefficienti misti distinti ha componenti non nulle in **esattamente otto** fattori C. Quindi una combinazione mista può uscire proprio dalla gabbia comune a tutti e quattro i rami puri. Non è un risultato d'integralità: siamo su Q, la fuoruscita formale non garantisce una particolare riduzione mod2, e non si afferma una curva esatta mista.

Replay:
```sh
python3 -B rank48-public/residual_curve_C_plane_obstruction.py
for v in 1_0_0_0 0_1_0_0 0_0_1_0 0_0_0_1; do
  python3 -B rank48-public/residual_curve_constant_terms.py 4x4x4_48_201 \
    rank48-public/4x4x4_48_201_residual_verified_rational_curve_$v.json
done
```
