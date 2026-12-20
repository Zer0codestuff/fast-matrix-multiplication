# C572 · Ballard decuple 149 chiuso dal lemma della potenza pura (anche residui nonconcisi)

**Rango ordinario 10 su C/Q** per il caso 149 della formula Ballard S2fix fissata, con proiezione 7×6×6 in modo 2. Totale **295/306**, 11 aperte. Non è un lower bound per tutte le formule MM3. C566 suggerisce il certificato e C571 lo ricostruisce da tutti i minori esatti, anche per 212 come controllo indipendente.

Usa ℓ=x₃, k=3. Nel complemento ℓ=0 due righe fisse hanno la medesima forma `q=y₄−y₅`, con coefficienti di colonna `(0,1,0,1,0,0)` e `(0,0,0,0,0,1)` (vedi coordinate C571). Il quoziente per queste due colonne fornisce quattro minori esatti: per le colonne (0,1,3) e righe rispettivamente `(0,3,4)`, `(1,2,3)`, `(1,3,5)`, `(2,3,4)`, otteniamo

`x₂x₃²−x₃²x₆`, `x₂x₃²−x₂x₃x₆`, `x₂x₃x₆`, `x₃³−x₃²x₆`.

La combinazione con coefficienti −1,+1,+1,+1 è **x₃³**. C565 elimina allora ogni anchor ipotetico fuori ℓ=0, inclusi quelli di residuo nonconciso: la potenza pura vincola a scalari gli elementi semisemplici nel blocco spento, e il minore quadrato impedisce che i generatori proiettati abbiano lo span richiesto.
