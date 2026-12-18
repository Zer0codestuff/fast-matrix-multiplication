# FMM-F35. Censimento dei sei rilasci: 897.184 scelte escluse su 906.192

Per provare un 48 binario DPS201 congelando 26 dei prodotti nativi, il residuo dovrebbe avere rango al più 22. Con sei rilasci, i conteggi esatti sono:

| esito del peeling | numero | esito per il rank22 residuo |
|--|--:|--|
| nucleo nullo | 768.832 | esclusi |
| nucleo da 4 | 112.464 | esclusi da F33 |
| nucleo da 5, orbita (3,3,4) | 13.248 | esclusi da F34 più un peeling |
| nucleo da 5, orbita (3,3,3) | 4.992 | rango ≥22, non decisi |
| nucleo da 6, dimensioni esterne totali 12 | 2.640 | rango esatto 23 |
| nucleo da 6, dimensioni esterne totali 11 | 3.984 | rango ≥22, non decisi |
| nucleo da 6, dimensioni esterne totali 9 | 32 | rango ≥20, non decisi |

I nucleo da 6 si riducono a 15 orbite (sei con cap12, otto con cap11, una con cap9) sotto le 1.152 azioni verificate in F24. I file `*_release6_binary_orbits.json` e `*_frozen_anchor_peeling_upto6.json` salvano il censimento. Le due categorie dei 18.240 peel a cinque sono ricalcolate direttamente dalle due orbite F34: si aggiunge un prodotto con almeno due etichette private nel nuovo insieme. Il nucleo è indipendente dall'ordine di peeling, poiché rimuovere un termine non può far perdere l'unicità a un'etichetta residua.

## Certificati per le orbite a sei

La prova di F34 usa l'unione dei matroidi sugli spazi esterni per uccidere i sei prodotti originari e altri cap−6 prodotti della fattorizzazione. Nel test e+d+dim U+dim V+dim W≥cap, si valuta d nel quoziente per U⊗V⊗W. Per un qualsiasi sottospazio di contrazioni contenuto nell'annullatore di U (rispettivamente V,W), la proiezione della pencil esterna non vede il blocco U⊗V⊗W, e ogni dyad attivo contribuisce in esattamente metà delle forme della famiglia. Otteniamo quindi il lower bound d≥ceil(∑ ranghi / 2^(dim−1)). Il programma precomputa il massimo su tutti questi sottospazi, in tutti e tre i modi. Per cap11 e cap9 non serve nessun altro taglio.

Per ciascuna delle sei orbite cap12, questa combinazione esclude tutte le scelte tranne (U,V,W)=(0,0,0). Il caso rimanente chiede che il tensore esterno completo abbia rango almeno sei. Tutte le sei formule binarie con cinque dyad sono UNSAT, con **sei DRAT verificati indipendentemente**. L'unione ha quindi rango 12 e si possono proiettare via sei termini candidati; F30 dà ≥23 e 17+6 dà l'upper esatto.

Replay in `rank48-public/residual_release6_outer_matroid_fast.py` (argomenti 12, 11, 9); prove `rank48-public/proofs/release6_outer_matroid_*_1.{cnf,drat}.gz` e file `.check.log` con `s VERIFIED`. Restano **9.008** sei-rilasci ammissibili per i soli lower bound, non un algoritmo di rango48.
