# FMM-F51. Censimento delle rimozioni di sette prodotti

**Teorema verificato.** Nessun algoritmo di 48 prodotti su Z o Z₍₂₎ può ridurre a uno schema che conserva almeno **40** prodotti binari con AT47, KM47, C3, C4 o C5. Il rango 48 intero generale non è deciso. Per sei o meno rimozioni il risultato è già F48.

Il censimento di sette rimozioni visita direttamente tutte le 62.891.499 scelte per seed (cioè 314.457.495 scelte con il seed considerato come etichetta). Per ciascuna scelta mantiene mediante eliminazione binaria i tre sottospazi delle relazioni tra i sette fattori rimossi, senza memorizzare tutte le scelte. Ogni tipo grezzo viene poi quozientato simultaneamente per permutazione dei sette indici e permutazione dei tre modi. Si calcola di nuovo un testimone per ogni tipo grezzo nella versione Python. I casi rimanenti completamente indipendenti sono coperti dal lemma diagonale F47.

| Seed | Scelte indipendenti | Scelte non indipendenti |
|---|---:|---:|
| AT47 | 54.121.976 | 8.769.523 |
| KM47 | 54.406.609 | 8.484.890 |
| C3 | 54.075.127 | 8.816.372 |
| C4 | 54.679.004 | 8.212.495 |
| C5 | 54.155.128 | 8.736.371 |

I tipi non diagonali sono 267: 108 con marginale nativa massima 7 e 159 con marginale massima 6. In ogni span accoppiato di ciascuno dei cinque seed, F49 verifica direttamente che il solo eventuale dyad rank-one extra richiede supporto 47; in particolare non appare alcun extra in sette rimozioni. Ne segue lo stesso criterio di compressione di F48: una marginale candidata di dimensione 8 comporta una scissione immediata o è impossibile. Restano quindi chart 7³, con una marginale nativa piena o di codimensione uno.

Il ramo a marginale nativa piena è completo: 108 tipi, 164.359 decomposizioni a otto prodotti nei chart rispettivi, tutte raggiungibili da split in al più cinque flip. Il ramo codim1 è anch'esso completo: 159 tipi, 254.012 decomposizioni a otto prodotti, tutte raggiungibili in al più otto flip. Reimmergendo i chart, tutti gli endpoint appartengono al vicinato escluso in F42 e dunque non si sollevano modulo4. Il ramo codim1 usa lo stesso argomento F48 per classificare i piani dei bucket. Come accelerazione certificabile, prima di enumerare i sottoinsiemi dei dyad disponibili di un piano, verifichiamo se il loro span contiene W: è sufficiente calcolare il sottospazio in W generato dai dyad rank-one interni, dalle differenze dentro ciascun bucket e, se tutti e tre i bucket nonzero esistono, dalla somma di un rappresentante da ognuno. Questa somma appartiene a W perché le tre etichette sono quelle nonzero dello stesso piano. Il filtro non può escludere alcuna decomposizione candidata.

Replay:
    clang++ -O3 -std=c++20 class-seeds/arbitrary-single/seed_removal_types_stream.cpp -o class-seeds/arbitrary-single/seed_removal_types_stream.run
    python3 -B class-seeds/arbitrary-single/seed_removal_types_stream.py 7
    python3 -B class-seeds/arbitrary-single/dependent_full_axis_bucket.py 7
    clang++ -O3 -std=c++20 class-seeds/arbitrary-single/dependent_codim1_fast.cpp -o class-seeds/arbitrary-single/dependent_codim1_fast.run
    python3 -B class-seeds/arbitrary-single/dependent_codim1_axis_bucket.py 7 all fast
