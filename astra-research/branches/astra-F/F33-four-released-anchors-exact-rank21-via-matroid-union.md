# FMM-F33. La fibra con quattro ancoraggi rilasciati ha rango binario 21

**Teorema.** Qualunque schema binario DPS201 che mantenga almeno 28 dei 32 prodotti ancorati ha almeno **49** prodotti di moltiplicazione. Lo stesso vale su Z o su un anello che si riduca a F₂ nel chart fissato. Dato un eventuale algoritmo integralmente a 48, almeno cinque degli ancoraggi DPS201 devono perciò cambiare. Non è un lower bound per M₄ senza ancoraggi. Il solo nucleo a quattro rilasci non risolto da F24, `(0,1,20,28)`, ha **rango residuo esatto 21**; prova indipendente dal numero di addendi visibili nel quoziente C. Il rank21 superiore è F30 più i quattro prodotti rilasciati.

## Proiezione costruita con unione di matroidi

Il tensore residuo è T+G₁+⋯+G₄, con T nello spazio nativo 8×8×8. I quozienti esterni per il nativo hanno dimensioni 3, 3, 2. Data una fattorizzazione candidata, prendiamo come elementi distinti i quattro G_i originari e tutti i prodotti candidati con C esterno nonzero. Sulle loro etichette esterne definiamo tre matroidi vettoriali A, B, C; nel matroide C rendiamo tutti i prodotti candidati loop (non selezionabili), lasciando le etichette C dei G_i invariate.

I quattro elementi G_i sono indipendenti nell'unione: basta assegnare un rappresentante di ciascuna delle due etichette C al modo C e assegnare un elemento ciascuno ad A e B. Se l'unione ha rango 8, estendiamo i quattro originali a una base di otto, aggiungendo quattro prodotti candidati. Una partizione nei tre insiemi indipendenti dà, per ogni modo, una lista di vettori esterni indipendenti. Si può scegliere una proiezione verso il nativo, identica sul nativo, che uccida tutti i fattori assegnati: basta assegnare alle etichette esterne indipendenti l'opposto della loro parte nativa, estendendo poi linearmente. Le tre proiezioni uccidono quindi sia i quattro G_i sia i quattro prodotti candidati scelti, lasciando intatto T. Per F30, se r è il numero di prodotti candidati, r−4≥17.

## Certificato esatto del rango di unione

Per il teorema dell'unione di matroidi, una deficienza di rango 8 richiederebbe un sottoinsieme S del ground set con |E\S|+dim A(S)+dim B(S)+dim C(S)≤7, dove gli span sono negli spazi esterni e i candidati sono loop in C. Scriviamo U=A(S), V=B(S), W=C(S). Sia e(U,V,W) il numero dei quattro originali con almeno una etichetta fuori dai tre sottospazi: ciascuno sta necessariamente fuori S. Inoltre, comprimendo anche gli originali nel puro quoziente esterno otteniamo un tensore Q 3×3×2. Nel quoziente lineare per U⊗V⊗F₂², Q è la somma delle immagini dei candidati col fattore A esterno fuori U o B esterno fuori V, tutti fuori S. Il numero di tali candidati è almeno d(U,V), la distanza esatta di quello stesso Q da zero in numero di immagini di dyad esterni. Ne segue la condizione necessaria:

> e(U,V,W) + d(U,V) + dim U + dim V + dim W ≤ 7.

La verifica enumera **16×16×5 = 1.280** scelte di sottospazi e non ne trova nessuna. Per ogni U,V, determinare d richiede solo il dizionario dei 147 prodotti nonzero nel 3×3×2, proiettati nel quoziente; si riconoscono esattamente i pesi 0–3 per membership e meet-in-the-middle, e il peso è al più 4 per i quattro G_i originari. Il primo programma riduce modulo una base di U⊗V⊗F₂² in coordinate ambientali; il secondo ricostruisce indipendentemente i fattori esterni dalle immersioni intere e usa basi complementari seguite da cancellazione del blocco. Il margine sopra il minimo richiesto 8 nelle 1.280 disuguaglianze è rispettivamente 0,1,2,3,4,5 in **2,93,428,553,188,16** casi. In particolare i due casi al margine sono inclusi, senza tagli di approssimazione.

## Replay

```sh
python3 -B rank48-public/residual_release4_outer_matroid_deficiency.py
python3 -B rank48-public/verify_release4_outer_matroid_deficiency.py
```

Per F24 le altre scelte si riducono a peeling additivo o al caso additivo `(2,2,4)`, già chiusi. I calcoli per supporto parziale F31/F32 sono superati per questa fibra.
