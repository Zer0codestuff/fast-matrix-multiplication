# FMM-F03. Enumerazione esatta della sezione 2-adica AlphaTensor+3

Stesso scheletro binario rank50 di F01, con i primi 47 termini AlphaTensor e le tre correzioni fissate **modulo 2**. Le classi qui sono punti della specifica sezione normalizzata modulo 4, non classi di equivalenza di tutti gli algoritmi 50. Non segue una barriera al rango 49 senza vincoli.

## Precisione e restrizione di rappresentante

Il Jacobiano rank2159 dà kernel di dimensione 241, con gauge rank145. Imponendo le 83 equazioni che rimangono lineari dopo proiezione modulo lo span quadratico, la sezione affine candidabile ha 13 parametri, cioè 8.192 punti. Per i due vincoli mod8 sopravvivono esattamente **5.120** punti. Per ciascuno, si cerca il lift mod16 lasciando libera la cifra precedente, non solo il portatore scelto: **2.944** ammettono almeno un lift mod16 e **2.176** no. Il passo di lookback è lineare in queste variazioni; al passaggio da mod8 a mod16 il quadrato della variazione di 4 è zero. Dei 2.944, il particolare rappresentante bilanciato scelto dall'algoritmo è esatto su Z in sette classi; negli altri 2.937 casi il test non conclude contro un lift su Z.

## Alfabeto {-2,-1,0,1,2} nella sezione fissata

Per un punto modulo 4 fissato, le coordinate di residuo 0,1,3 hanno unico rappresentante nell'alfabeto; per quelle di residuo 2 c'è la scelta fra +2 e −2. Cambiare il segno è una variazione di 4 e le condizioni mod8 sono dunque lineari. Delle 5.120 classi mod8 originarie, **5.106** falliscono sotto questo vincolo di segno. Per le 14 restanti, il kernel lineare della scelta dei segni ha dimensione zero in otto casi, uno in sei casi. Tutte le 20 scelte sono state enumerate e ciascuna verifica **esattamente** tutte le 4.096 equazioni su Z. Il migliore schema ha **484** coefficienti nonzero e **15** coefficienti pari nonzero nei primi 47 prodotti. Undici è il minimo dei coefficienti pari nativi già nei candidati della sezione mod4, ma non è raggiunto dagli schemi esatti a coefficienti limitati. Questo non esclude altri rappresentanti con piccolo alfabeto *fuori* dalla sezione scelta: riscalamenti unitari e cambi di base usati per fissare il gauge non preservano in generale l'alfabeto.

## Tentativo di scendere a due correzioni via quoziente

Dai completamenti integrali sopra si ricavano 13 triple distinte di correzioni nel quoziente esatto del Jacobiano. Con il seed originale F01, le 14 triple sono usate come semi per una ricerca a fascio di variazioni che preservano il carry, con mutazioni congiunte lineari delle direzioni e flip tra prodotti. Risultato **negativo, non esaustivo**: in nove livelli visitati 5.526 stati, 5.562 verifiche dirette affini verso coppie, nessuna coppia identificata. Non aggiunge un'esclusione universale al risultato F01.

## Riproduzione

Dalla radice del ramo, `python3 -B reduce_quadratic.py`, `python3 -B enumerate_integer_deformations.py`, `python3 -B enumerate_bounded_integer_lifts.py`, `python3 -B quotient_correction_walk.py`. Output esatti già salvati in `at50_mod8_reduced_quadratic.json`, `at50_integer_deformations_8192.json`, `at50_bounded_integer_deformations.json`, `at47_rank2_quotient_walk.json`.
