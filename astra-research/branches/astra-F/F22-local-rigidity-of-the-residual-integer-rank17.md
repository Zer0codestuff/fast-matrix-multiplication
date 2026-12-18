# FMM-F22. Nessuna compressione locale di al più sette prodotti nel seme rank17

Per lo specifico schema binario a 17 termini che si solleva allo schema intero ancorato di F21, nessuna sottosomma di 2, 3, 4, 5, 6 o 7 termini ha una fattorizzazione binaria più corta. Conseguenza: nessuna sostituzione intera più corta di tali sottosomme dei prodotti di F21, perché la riduzione mod2 produrrebbe il caso binario escluso. Non vale come prova contro mosse più ampie o schemi diversi.

In ciascuna modalità i 17 prodotti di Kronecker nelle altre due sono indipendenti. Perciò in ogni sottosomma il rango del flattening è esattamente il rango dello span dei singoli fattori. Questo chiude tutti i casi di ordine 2–4 e quasi tutti dei successivi. Per altri casi ho usato commutatori di slice invertibili, idempotenza delle slice normalizzate nel caso tight in F2 e un criterio di pencil valido anche se manca una slice invertibile su F2.

**Criterio del pencil saturo.** Con due dimensioni uguali al rank budget (n), le famiglie di fattori in quei modi sono basi. Ogni slice contratta ha rango uguale al numero di fattori C attivi, quindi la trasformata di Walsh del vettore di ranghi determina univocamente molteplicità intere nonnegative dei fattori C. Si può inoltre ricostruire o escludere l'algoritmo senza solver: per una direzione C certa, l'intersezione delle immagini delle matrici che la attivano deve essere lo span dei fattori del suo blocco, perché per qualsiasi altra direzione di C si può trovare una forma che attiva la prima e non l'altra. La decomposizione diretta di questi spazi e le proiezioni di tutte le slice danno un controllo sufficiente e costruttivo. Nei casi rimasti a 6 e 7 vince già l'integralità della trasformata di Walsh (oltre alle formule SAT successive).

Conteggi:
- s=5: 6.178 flattening, 10 commutatori.
- s=6: 12.087 flattening, 283 commutatori/idempotenza, 6 Walsh.
- s=7: 17.028 flattening, 2.208 commutatori/idempotenza, 183 Walsh, **29 SAT UNSAT con DRAT verificato**.
- s=8: non tutto chiuso.

Replay:
```sh
p=rank48-public/4x4x4_48_201_residual_rank17_binary_verified_flip.json
python3 -B rank48-public/residual_rank17_subset_search.py 4x4x4_48_201 "$p" 2 5
python3 -B rank48-public/residual_rank17_subset_search.py 4x4x4_48_201 "$p" 6 8
python3 -B rank48-public/residual_rank17_saturated_pencil_exact.py 4x4x4_48_201 "$p" 6 8
python3 -B rank48-public/residual_local_subset_sat.py 4x4x4_48_201 "$p" 6 8 300000
```

I 29 input/proof compressi sono in `rank48-public/proofs/4x4x4_48_201_rank17_local_sat_*`; tutte le righe `s VERIFIED` sono archiviate, riepilogo `rank48-public/residual_local_subset_sat_201_independent_verification.log`.
