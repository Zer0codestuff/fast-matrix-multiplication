# FMM-F07. Rank 48 pubblici: almeno 16 addendi restano frazionari sotto isotopia

## Risultato e ambito

Sono state verificate tutte le equazioni razionali standard di Brent per 14 triple L/R/P da PLinOpt degli autori Dumas–Pernet–Sedoglavic e collaboratori, e per la rappresentazione di riferimento del [catalogo Lille](https://fmm.univ-lille.fr/4x4x4.html), che può duplicare una delle varianti. Le fonti primarie includono il [paper DPS](https://arxiv.org/abs/2506.13242) e la [raccolta degli autori](https://github.com/jgdumas/plinopt); commit e SHA-256 dei file sono in `rank48-public/`. Sedici altri gruppi di file non rappresentano direttamente una decomposizione standard nelle dimensioni e convenzioni controllate (per esempio matrici di cambi base o prodotti in una base alternativa); non sono oggetto del teorema e non vanno chiamati algoritmi sbagliati. Non si presume che le 14 varianti siano classi distinte.

Per ciascuna delle 14 varianti standard PLinOpt, è stato generato un grafo le cui 48 componenti sono i termini rank1: si mette un lato quando una contrazione dei due tensori ha valore non intero. I certificati di 16 lati disgiunti dimostrano che sotto **ogni** tripla comune di cambi di base condivisi almeno **16** termini restano frazionari. Questo limite è raggiunto dalle varianti standard `201` e `canonical` nelle loro basi pubblicate (32 primitivi interi e 16 di denominatore 4); è quindi esatto almeno nelle loro orbite. Non è un lower bound per tutti gli algoritmi di rango48: una decomposizione nuova, non ottenuta con isotopia di questi termini, non è esclusa.

## Invarianza ed esattezza

Una decomposizione è una somma di termini T_i = A_i⊗B_i⊗C_i in convenzione ciclica. Un termine può comprendere un peso razionale distribuito fra i fattori. Ogni chiusura degli indici fra coppie dei due tensori, usando contrazioni di matrici che condividono l'indice, è un polinomio bilineare con coefficienti interi in T_i, T_j. Se entrambi sono interi, la contrazione è intera. Sotto l'isotopia comune `A_i -> P A_i Q^-1`, `B_i -> Q B_i R^-1`, `C_i -> R C_i P^-1`, le basi intermedie si cancellano lungo ogni ciclo; la traccia del prodotto resta invariata. I riscalamenti fra fattori del singolo termine non cambiano il tensore né queste contrazioni. Il ragionamento vale anche nell'anello 2-adico.

Per esempio la contrazione a un ciclo `tr(A_0 B_0 C_0 A_11 B_11 C_11)` del file pubblico `4x4x4_48_rational`, con indici 0-based e C in traccia, vale invece esattamente **1/2**. I 16 lati disgiunti nella stessa variante sono:
`(14,20),(11,0),(39,17),(33,40),(18,13),(24,12),(3,38),(37,32),(27,42),(31,41),(34,19),(47,4),(8,6),(43,28),(16,7),(21,45)`.
Ogni lato ha valore esatto e ciclo esplicito nel JSON, permettendo di verificare il limite senza fiducia nel branch-and-bound. Il massimo insieme indipendente ha 32 termini: ciò descrive il limite del *grafo*, non promette realizzabilità di tutte le assegnazioni di frazionarietà via un'isotopia.

## Identifica anche quali termini

In ciascuna delle 14 varianti verificate, i 16 nodi di grado 24 hanno ranghi matriciali (2,2,2), i 32 di grado 8 hanno ranghi (1,1,1). I 32 ultimi sono indipendenti; ciascun nodo del gruppo da 16 è collegato a 16 nodi del gruppo da 32. Se un vertex cover lascia scoperti k nodi del primo gruppo, deve includere tutti i loro vicini del secondo gruppo, almeno 2k per doppio conteggio (ogni nodo del secondo ha grado 8). Ha allora almeno (16−k)+2k = 16+k nodi. Quindi qualunque realizzazione con esattamente 16 termini frazionari deve averli precisamente sui 16 termini di rango matriciale (2,2,2).

## Replay

```sh
python3 -B rank48-public/audit_integrality.py
python3 -B rank48-public/fractional_term_graph.py 4x4x4_48_rational 4x4x4_48_201 4x4x4_48_canonical 4x4x4_48_accurate_261 C3
```

Per tutte le varianti standard: gli input sono fissati da SHA e i risultati sono nei file `*_fractionality_graph.json`; `unique_cover_rank48.json` contiene le classi di nodi verificate, e `rank48_isotopy_certificates.json` contiene le verifiche di Brent e gli esempi a un ciclo. Lo stesso metodo sullo schema C3 di F06 dà tre lati disgiunti e almeno tre termini non interi, limite raggiunto già nella sua rappresentazione.
