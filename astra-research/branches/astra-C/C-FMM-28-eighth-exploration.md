# C-FMM-28 · Ottava restrizione, candidate esatte ma dominate nello snapshot fissato

Verificate su Q senza violazioni e con tre prove a blocchi (`C-FMM-28-eighth-verification.jsonl`):

- `30x38x38_m21615_C22_cut8-0-29-row_Q.txt.gz`, digest `339e4ec39d4206df61d04fa947fc065ff0c4cd5edce5f34e824faaabaef569d8`;
- `32x40x40_m25077_C22_cut8-0-31-row_Q.txt.gz`, digest `de15bc8465ad1d07732dc8bf92ddd5f0f87a7301016a5a7a8094db0e7d109b03`;
- `38x40x34_m25031_C22_cut8-0-2-col_Q.txt.gz` (permutazione ciclica di 34×38×40), digest `86b3d1a0906877bbd2ba53709ed717b21ad9a0f47d8052262557c209627e7ada`.

La chiusura cap64 comprendente C26 e le due formule C27 **non migliora** con questi tre ingressi (`C-FMM-28-eighth-cap64-allranks.json`). Neppure la formula congetturale dai due casi omogenei `R−60d−87`, se aggiunta come upper bound ipotetico, cambierebbe la tabella cap64 nel confronto (`C-FMM-28-conditional-cap64-allranks.json`). I due casi numerici non provano quella formula, e il confronto condizionale non è un risultato positivo.

Per andare oltre le mosse greedi, `C22_scan_cut_compressed.py` prova più assi, coordinate e basi utilizzando solo i coefficienti delle coordinate libere e quattro proiezioni delle altre. Soltanto i migliori candidati vengono materializzati mediante `C22_sparse_late_cut.py` (sostituzione razionale esatta su dizionari sparsi); i ranghi scout sono indicazioni, non certificati da soli.
