# FMM-F34. Una sola orbita rimasta con cinque ancoraggi rilasciati

F33 esclude ogni 48 binario con al più quattro rilasci dei 32 prodotti nativi DPS201. Dei 201.376 modi di scegliere cinque rilasci, 191.104 non lasciano nucleo dopo il peeling, 9.504 si riducono a un nucleo da quattro e 768 hanno nucleo da cinque. Il nuovo certificato chiude una delle due orbite a cinque, di taglia 576, lasciando un'unica orbita di **192** possibili cinquine; nella sua fibra 11³ il rango è in [21,22]. Con 27 prodotti fissati, il rango target per un 48 è 21. Il risultato vale in caratteristica due binaria e per restrizione intera/2-locale; non è un bound senza gli ancoraggi.

## Due orbite per il nucleo a cinque

Le 1.152 azioni verificate in F24 riuniscono i 768 nuclei in due orbite, ricostruite da `prepare_release5_binary_orbits.py`:

| rappresentante | dimensioni esterne | cardinalità | rango residuo |
|--|--|--:|--:|
| (0,1,2,20,28) | (3,3,3) | 192 | 21 oppure 22 |
| (0,1,5,17,42) | (3,3,4) | 576 | 22 |

## Certificato matroidale

Estendiamo F33 a tutti e tre i modi, senza rendere loop i candidati in C. Il ground set comprende i cinque prodotti rilasciati originali e tutti i prodotti di una decomposizione candidata. I cinque originali sono indipendenti nell'unione (li si può assegnare a gruppi di assi esterni indipendenti, direttamente dalle etichette). Per tre sottospazi esterni U,V,W, sia e il numero degli originali con almeno una etichetta fuori, e d la distanza del puro tensore esterno nel quoziente per U⊗V⊗W usando immagini dei dyad. Per il teorema di unione, il rango è almeno t se per tutti i sottospazi vale e+d+dim U+dim V+dim W≥t. L'argomento è identico a F33 salvo che adesso i tre fattori candidati sono tutti disponibili, e i candidati esterni alla terna U,V,W rendono il quoziente Q.

Lo script `residual_release5_outer_matroid_deficiency.py` enumera **4.096** o **17.152** sottospazi tripli e verifica il bound rispettivamente con t=9 o10. Per ogni terna, se e+dimensioni è già sufficiente non serve una ricerca; altrimenti calcola d almeno fino alla soglia richiesta con dizionario esatto su F₂ e meet-in-the-middle (al massimo quattro addendi da escludere). Zero casi residui. Estendendo i cinque originali a una base dell'unione, scegliamo altri quattro o cinque prodotti candidati, e costruiamo le proiezioni che fissano il cubo nativo e uccidono ognuno dei prodotti selezionati. F30 implica che almeno 17 sopravvivano. In entrambi i casi lo schema originale da 17 più cinque prodotti dà la fattorizzazione superiore.

Per la prima orbita, 9 è il massimo rango ottenibile da questo solo argomento: la somma delle dimensioni esterne è 9. L'intervallo [21,22] non è dunque un timeout del certificatore; per separare i due valori serve un ulteriore vincolo o una nuova fattorizzazione. Il file `prepare_release5_hard_search_201.log` registra 80 semi verificati a rango22 per la ricerca positiva.
