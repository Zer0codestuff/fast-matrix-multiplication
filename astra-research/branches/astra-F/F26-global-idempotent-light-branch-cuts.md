# FMM-F26. Tagli globali esatti sui blocchi della slice leggera

Per le due orbite di slice invertibili leggere F12 (maschere C 4 e 7), normalizziamo la slice a identità. Un ottetto leggero rank16 allora dà lo spazio D delle matrici diagonali in una sua base, e ogni elemento di D∩W è un idempotente (W è lo span delle contrazioni), con tutti gli elementi commutanti. Contare e diagonalizzare simultaneamente i sottospazi di idempotenti in W è un controllo esaustivo su F2 (solo 256 matrici per pencil).

- Maschera 4: 50 idempotenti, 24 sottospazi di dimensione 2 contenenti I; ciascun idempotente non scalare ha profilo di autospazi (4,4). Quattro sottospazi di dimensione 3 contengono I, tutti con blocchi (2,2,2,2); nessun sottospazio di dimensione 4.
- Maschera 7: 30 idempotenti, 14 sottospazi di dimensione 2 contenenti I, tutti profilo (4,4); nessun sottospazio di dimensione 3.

Di conseguenza H=D+W ha dim≥13. Tutti gli ottetti D con dim H=13, in modo 4, sono **esattamente 324**: 4 scelte del sottospazio comune e (3^4) scelte di basi non ordinate dei quattro blocchi da due. L'enumerazione esatta del dizionario di F25 chiude tutti i 324.

Per dim H=14, fissiamo l'unico idempotente 4+4 mod I. Proiettare sui due blocchi matriciali incrociati annulla tutti gli otto prodotti di D e trasforma ciascuno degli altri prodotti in una coppia di matrici 4×4 ciascuna rank1 o zero. Il dizionario contiene esattamente tutte tali coppie, 51.075 nonzero. Fra i 38 idempotenti, in **14** casi il sottospazio dei blocchi incrociati non giace nello span di otto coppie: 12 per la maschera 4 e due (160 e 219 mod 7) per la maschera 7. Sono tutti casi di dim6 nel quoziente, risolti con ricerca esatta di tutti i piani di sindromi (dimensione massima 2). I 24 casi rimasti hanno una copertura nel quoziente e questo non costituisce un algoritmo nel tensore originale. Rimane aperto anche dim H=15.

Replay:
```sh
python3 -B rank48-public/residual_light_slice_idempotents.py 4x4x4_48_201 4 7
python3 -B rank48-public/prepare_light_idempotent_octads.py 4x4x4_48_201 4 3 > rank48-public/residual_frozen_octad_global_dim13_201.in
rank48-public/residual_frozen_octad_dictionary3.run 0 982134 < rank48-public/residual_frozen_octad_global_dim13_201.in
python3 -B rank48-public/residual_light_offblock_pencil.py 4x4x4_48_201
rank48-public/residual_light_offblock_pencil_dictionary.run < rank48-public/residual_light_offblock_pencil_201.in
```

## Completamento dell'esclusione, 18 dicembre

La verifica dei 24 casi rimasti li elimina tutti. **Per ogni eventuale schema binario con ≤16 prodotti, in un chart di slice leggera F12, deve valere dim(D+W)=15.** Il bound 15 è anche quello superiore perché I è comune. La verifica vale anche con meno di otto termini inattivi: li si pad con termini a contributo zero.

Gli stabilizzatori certificati (48 azioni per C=4, quattro per C=7) portano i superstiti in **sei** rappresentanti: `(4,1),(4,25),(7,8),(7,9),(7,10),(7,26)`. Lo script `verify_offblock_final_branch_reduction.py` ricalcola le orbite a partire dal pullback duale e confronta le esclusioni del dizionario, senza assumere la completezza del gruppo di simmetria.

- **(4,1),(4,25).** Nessun vettore rank-one proiettato è in Woff, di dimensione 5; nessuna copertura con ≤6 vettori. Per ciascun piano di sindromi (dimensione 2 o 3) e completamento, l'enumerazione prende le otto proiezioni come multinsieme (rango 7) o come insieme (rango 8), con possibili zeri nel primo caso. I lift 8×8 di ciascuna proiezione si enumerano una volta come tutti i 65.025 dyad nonzero, più lo zero. Il rango 7 dà una relazione: tutti i pattern binari per i coefficienti in quella relazione si provano, vincolati soltanto ad annullarsi sulla forma leggera. Le contrazioni residue devono essere coppie di proiettori commutanti. Per ciascuno dei due id: **4** piani di dim7, **391.409** piani di dim8, **2.498.789** famiglie di proiezioni e **4.462.709** lift completi; nessuno passa.
- **(7,9),(7,10).** Il dizionario lascia per ciascuno **otto** piani (tutti con rango 8). Ciascuno contiene esattamente otto proiezioni rank-one, tutte coi due blocchi incrociati nonzero, quindi sia il lift sia i coefficienti C sono unici. Ognuna delle 16 possibilità fallisce su una contrazione diagonale non idempotente.
- **(7,8),(7,26).** Nella pencil offblock di dimensione 6 ci sono esattamente sei proiezioni rank-one nonzero, indipendenti e coi lift unici. Se tutti gli inattivi proiettano in questa pencil, i sei lift risultano obbligati. Le contrazioni lasciate nei due blocchi diagonali hanno distanza massima 2 da un idempotente separatamente (testimoni 48/34 per id8, 33/33 per id26); occorrerebbero quindi almeno quattro dyad puramente diagonali, perché ciascuno tocca un solo blocco. Restano invece al più due. Nei casi di rango offblock 7/8, sulle forme che annullano i coefficienti canonici rimossi si può sottrarre il sottoschema mantenuto, poi rimane rispettivamente una traduzione comune per la relazione oppure nessuna; l'enumerazione esatta nei due blocchi 4×4 forza almeno 2/4 rimozioni. Questo vincola il numero di candidati nei bucket di sindrome. Per ciascuno dei due id: **286** piani di dim7, **270.855** piani di dim8, **546.741** famiglie di proiezioni e **77.891.901** lift; nessuno passa.

Riferimenti di replay (tutti locali): `residual_light_offblock_pencil_syndromes_201.log`, `residual_complete_offblock_lifts_201.log`, `verify_offblock_final_branch_reduction_201.log`, `residual_light_offblock_complete5_201.log`, `residual_light_offblock_complete6_201.log`. I due enumeratori C++ si compilano `clang++ -O3 -std=c++17` e leggono i rispettivi `*_201.in`. Per verificare i casi di lift unico, eseguire `python3 -B rank48-public/residual_complete_offblock_lifts.py 4x4x4_48_201`; per le maschere di rimozione e il caso diagonale, `python3 -B rank48-public/residual_complete_offblock_lifts_7x8_26.py 4x4x4_48_201` e `python3 -B rank48-public/verify_offblock_final_branch_reduction.py`.
