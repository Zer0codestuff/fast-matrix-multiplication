# C530/531 · Tre nuovi decuple Ballard rango esatto 10, da una sostituzione forzata

Scopo: rango ordinario in caratteristica zero, formula ciclica Ballard S2fix fissata a 23 prodotti e ordine dei termini in `fmm_ballard_standard_cyclic_two_fixed.py`. Non abbassa il rango di MM3, e non riguarda altre decomposizioni.

| Caso | Operazioni unitarie nella prima carta | Rango ipotetico quoziente | Koszul dopo quoziente | Ostacolo |
|---|---:|---:|---:|---|
|139|47/49; minori 2×2 costringono un punto|8|47/48|entrambi gli involucri |
|164|42/43; entrate forzano un punto|7|14/14|involucri saturi |
|113|18/19; entrate forzano un punto|6|11/12|entrambi gli involucri |

Sia `s≤9` il rango ipotetico. Dalla concisione, in ogni carta con k coordinate eliminate esistono k addendi con sotto-matrice invertibile su tali coordinate. Si eliminano mediante una proiezione della forma `coordinates(V)−Z·coordinates(K)`, di rango residuo ≤9−k. La prima verifica rigioca le operazioni unitarie con coefficienti razionali, ricostruisce i minori del residuo e dimostra che l'unica matrice Z possibile è quella salvata (anche su chiusura algebrica, via gcd monovariati square-free). A partire da quell'esatto quoziente la seconda verifica ricostruisce la Koszul e gli involucri di rank-one in aritmetica esatta. Lo script `fmm_Ballard_ten_link_forced_envelope.py` ricostruisce indipendentemente ciascuna proiezione a partire dai fattori 9D originari e verifica che le righe del secondo proiettore ristrette alla formula sono nello spazio riga del quoziente corretto, con lo stesso ordine ciclico. L'upper bound 10 è ovvio per gli addendi fissati.

Input/audit: C529+C528+C530 per 139 e 164, C531 per 113. Con questi tre, **288/306** le classi residue a dieci termini certificate, 18 aperte. Le 306 erano dopo i filtri su 1.144.066 decuple concreti; non dare un conteggio concreto dei residui senza espandere esattamente le orbite.
