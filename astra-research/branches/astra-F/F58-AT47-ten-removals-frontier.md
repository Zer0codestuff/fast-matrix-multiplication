# FMM-F58. Frontiera esatta di dieci rimozioni in AT47

Il censimento separa le \({47\choose10}=5.178.066.751\) scelte di dieci addendi AT47. Per 5.177.782.483 esiste un modo con rango almeno nove (marginale piena o di corango uno, famiglia già ostruita da F52/F54/F55). Le 284.268 rimanenti hanno tutte le marginali al più otto; 237.315 hanno tripletta ordinata (8,8,8). Vedere class-seeds/arbitrary-single/deep_removals_AT47_n10_postcodim1.log per la tabella completa.

Sono **conteggi di maschere** con ranghi esatti, non prova del vicinato di raggio dieci. In particolare un vero aggiornamento con nove cambi può essere contenuto in una maschera di dieci, e la frontiera profonda rimane aperta. Per ogni maschera con marginale almeno nove, qualunque insieme minore di cambi veri ha corango al più uno nello stesso modo, o è già nel caso a sette cambi; dunque il taglio non è soltanto una statistica indipendente dal problema.

Il calcolo è stato reso riprendibile in 741 shard disgiunti per i due indici minimi. Per ciascuno, ogni ramo potato contribuisce esattamente il coefficiente binomiale delle estensioni residue, e il programma impone che la somma delle potature e dei campioni profondi == il totale del singolo shard. Il join verifica sia il totale combinatorio sia che nessuna scelta venga contata in due shard. La divisione serve solo a conservare lavoro durante disconnessioni Mac.

    cd class-seeds/arbitrary-single
    clang++ -O3 -std=c++17 deep_removals_sharded.cpp -o deep_removals_sharded.run
    python3 -B deep_removals_sharded.py 10 8 AT47

Successivi controlli in corso: classificazione esatta dei tipi lineari per codici di relazione (accelerata tramite isotopie certificate del seed), e filtro F57 per ogni sostituzione **concisa**. Per ora il filtro F57 su n=10 non riguarda eventuali sostituzioni non concise, né permette di presupporre unicità del rango locale 10.

Il quoziente esatto delle 284.268 maschere tramite 12 isotopie del seed e codici delle relazioni ha prodotto **4.878 tipi**. Esattamente dieci non hanno una marginale di rango otto. Il verificatore della decomposizione minima a quota 0/1/2 per la maggioranza dei tipi usa dyad fino a 8×8 in parole da 64 bit, ricostruendo poi ogni decomposizione candidata con Python. I tipi massimi 7 usano una quota addizionale, come in F57.

Checkpoint intermedio verificato: 73 tipi con **unica** decomposizione minima di dieci prodotti (121.026 posizioni), 82.266 maschere trattate dal taglio F57, 30.360 bloccate condizionalmente alla concisione; l'intersezione in cui anche l'unicità minima è provata è di **17.658 maschere completamente escluse**. L'argomento per proiettare un rank11 non conciso a un rank10 e provarne lo split è esattamente lo stesso di F56. Le quantità sono calcolate senza contare lo stesso caso più volte tramite deep_n10_checkpoint.py; il calcolo continua.

Aggiornamento: 186 tipi n10 con unica minima confermata (165.231 maschere), 151.995 maschere già trattate dalle equazioni modulo4 a due indici esterni, e **37.365 maschere profondamente escluse** dall'intersezione esatta. La parte non testata e quella sopravvissuta restano aperte; i conteggi sono dei dump locali, non estrapolazioni.

Tutti i 10 tipi senza rango marginale otto (279 maschere) e i 200 tipi più frequenti con rango massimo otto (173.592 maschere) hanno ora unica minima di dieci prodotti, certificata con le quote 0–3. Per il blocco profondo di 279, le equazioni F57 a due esterni chiudono esattamente **219**; le 60 maschere rimaste sono in sei orbite, tutte sopravvivono ai tagli a un esterno anche simultanei. Una ricerca costruttiva iniziale nelle sei orbite ha ispezionato 66 pairspan campionati senza trovare un nuovo schema binario a 11 prodotti locali. Il campione non chiude il ramo.

Il censimento orbitale del filtro F57 è ora completo per n=10: **24.088 orbite**, **284.268 maschere** verificate, **74.670** bloccate condizionalmente alla concisione; **55.533** di queste sono del tutto escluse poiché appartengono ai 210 tipi di minima unica già certificati. Per le altre 19.137 bloccate dal filtro non si asserisce l'esclusione di sostituzioni non concise: serve prima la verifica minima o un'altra argomentazione. I 209.598 casi che passano il filtro non sono lift, ma soltanto superstiti al test.

## Riavvio raggio 10: trasporto dai gadget C5 (05:41 CET)

Il confronto con tutti i 1.068 tipi C5 a minima unica trova
**524** tipi AT47 isomorfi (52.131 maschere). Per ciascuno si
verifica una permutazione dei dieci prodotti, una permutazione
dei modi e tre cambi di base binari invertibili. Si controllano
i fattori corrispondenti e l'immagine del tensore in tutte le
coordinate locali. Le isomorfie preservano la minima unica e
la disgiunzione da quei dieci termini, ma **non** trasportano
l'ostruzione ambiente modulo4 da uno schema esterno all'altro.

Nel primo replay, 53 tipi C5 con impossibilità esatta del
nuovo gadget disgiunto danno 38.898 maschere AT47; 26.100
sono aggiunte nuove, rispetto al taglio aritmetico. L'unione
delle verifiche di minima AT47 e trasferite arriva a 1.668
tipi e 214.284 maschere, incluse tutte le 74.670 certamente
bloccate al doppio-esterno. Primo totale verificato:
**100.770 su 284.268** profondi chiusi, 183.498 aperti; la coda
AT47 prosegue con ricerca binaria locale propria e ulteriori
trasporti C5 man mano che diventano disponibili.

    cd class-seeds/arbitrary-single
    python3 -B deep_n10_C5_checkpoint.py
    python3 -B deep_n10_cross_seed_replay.py
    python3 -B deep_n10_checkpoint.py
    python3 -B deep_n10_C5_fano_queue.py --name AT47 --unfiltered \
      --prefer-productive --engine deep_local_fano_productive_anchor.run \
      --seconds 120 --top 36

I journal dei trasporti e dei certificati locali sono
deep_n10_cross_seed_isom.jsonl e deep_n10_AT47_fano.jsonl.
La classificazione non è una dimostrazione di esclusione
dell'intero vicinato raggio dieci.
