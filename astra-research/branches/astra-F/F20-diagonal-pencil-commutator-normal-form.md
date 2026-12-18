# FMM-F20. Forma normale quadratica per la famiglia razionale nei due spazi C diagonali

Nel residuo razionale 8×8×8, imponiamo che ogni C giaccia in uno dei due spazi 6D (W_0=U_0+U_3) e (W_1=U_1+U_2) da F19. Non è un vincolo universale; sulla fibra intera questo regime è già ostruito da F19.

Quozientando da una parte per (W_1) e dall'altra per (W_0), ciascun pencil 8×8 ammette una contrazione invertibile. Perciò in una fattorizzazione di al più 16 prodotti servono esattamente otto termini in ciascun gruppo, nessuno nell'intersezione. Ciascuno dei due pencil ha due autovalori razionali distinti con molteplicità quattro dopo normalizzazione di una slice invertibile. In qualsiasi decomposizione di otto prodotti, i primi due fattori sono basi duali in quella normalizzazione e la seconda contrazione è diagonale in tale base. Dunque la ripartizione in quattro blocchi da quattro, e i relativi spazi A/B, è forzata dal pencil, non fissando artificialmente i vettori individuali.

I quattro spazi di matrici 4×4 contribuiscono al comune 4-spazio C restante: la mappa lineare 64→64 ha rango **48** e kernel **16**. Per ciascuna delle quattro coordinate C si usa un residuo in quel kernel, per un totale di 64 parametri. Ogni blocco di matrici deve essere simultaneamente diagonalizzabile, ovvero le quattro matrici normalizzate devono commutare e avere una base comune razionale di autovettori. Le condizioni di commutazione sono quadratriche, e il loro Jacobiano al punto DPS ha rango esatto **60**. Sulla carta in cui gli autovalori congiunti sono distinti il commutatore dà la condizione algebrica pertinente; non ogni soluzione razionale dei commutatori ha gli autovalori in Q.

Le due ripartizioni delle coordinate A e B in spazi 4D hanno intersezioni tutte di dimensione 2. Nelle basi delle quattro intersezioni, le 16 variabili lineari per coordinata sono quattro blocchi 2×2 su uno schema a quadrato: ciascun blocco entra con segni opposti nei due lati adiacenti. Le matrici di normalizzazione sui lati sono puramente off-diagonal rispetto alla partizione 2+2, e ciascuna matrice comune normalizzata ha blocchi diagonali scalari. Questa forma esatta è un punto di partenza più piccolo per ricostruire o classificare i rami misti; non afferma una curva mista razionale già certificata.

Replay:
```sh
python3 -B rank48-public/residual_diagonal_pencil_matcomp.py
python3 -B rank48-public/residual_diagonal_pencil_commuting.py
python3 -B rank48-public/residual_diagonal_pencil_square.py
```
