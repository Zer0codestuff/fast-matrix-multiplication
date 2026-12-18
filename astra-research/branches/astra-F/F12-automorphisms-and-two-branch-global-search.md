# FMM-F12. Due soli casi globali per il residuo binario rank16

## Simmetrie verificate sul residuo

Per ciascuno dei due residui binari 8×8×8 `201` e `canonical` di F08, ho trovato e verificato **192 automorfismi indotti da GL(4,F2)^3**. Non si presume che questi esauriscano tutti gli automorfismi intrinseci in GL(8,F2)^3; bastano per i tagli. La costruzione è deterministica: ciascuno degli span 8-dimensionali ereditati dalle matrici 4×4 contiene esattamente sei matrici rank1, con un grafo di sei lati disgiunti sulle direzioni sinistre e destre di rango span 3. Ogni azione ambientale deve rispettare questa corrispondenza. Si enumerano tutte le 20.160 matrici invertibili 4×4 binarie, si determinano le coppie che preservano il grafo rank1 e si verifica inoltre l'azione sull'intero span da otto generatori. Per ogni modalità si trovano 192 coppie ambientali compatibili; si chiudono i cicli dei tre cambi base e si verificano direttamente tutte le 512 equazioni del residuo per ogni tripla.

Nelle tre modalità, le 72 slice invertibili si dividono in quattro orbite di taglie **4, 8, 12, 48**. Il piano invertibile di F10 nella modalità C del residuo 201, le cui forme nonzero sono `4,49,53,83,87,98,102`, ha un elemento nell'orbita di taglia 4 (rappresentante `4`) e sei in quella di taglia 48 (rappresentante `7`). In presenza di una decomposizione di rango ≤16, F10 garantisce che una forma di quel piano attivi esattamente otto prodotti. Trasportando per l'automorfismo, basta quindi cercare **due** casi, maschere 4 e 7, non sette e non 72. Questo taglio è esatto e non presume che un qualsiasi termine resti nella decomposizione. Non c'è ancora una conclusione positiva o negativa sul rango 16.

I dati e le azioni esplicite sono `rank48-public/*_ambient_residual_symmetry.json`.

## Trasporto fra le due versioni

Ho verificato anche **192 trasporti binari esatti** dal residuo 201 al residuo canonical, confrontando le 512 equazioni direttamente. Otto trasporti mandano inoltre tutte le 14 coppie proiettate A/B e i loro fattori C al core proiettato dell'altra versione; preservano le due direzioni di bordo in A/B. Una prova binaria per ciascun modo di mantenere 13 coppie del core vale perciò in entrambe le versioni, così come i due casi senza vincolo di core coprono entrambi i residui. Non viene affermata un'equivalenza su Z. Il certificato è `rank48-public/201_to_canonical_ambient_binary_transports.json`.

## Normalizzazione SAT dei due casi

Il cambio binario sulle coordinate mette ciascuna maschera scelta come prima contrazione, e con un altro cambio ne normalizza la matrice invertibile a I. Si possono etichettare i primi otto addendi come quelli attivi. Le loro A e B sono basi duali; l'identità reciproca è imposta esplicitamente. Ordinando i due blocchi da otto, si usa lo stabilizzatore dell'elemento di orbita per scegliere il minimo possibile primo fattore A e quindi il minimo fattore B compatibile con lo stabilizzatore di A. Questo è soltanto simmetria, non una restrizione sui fattori possibili. Nessun budget esaurito è contato come UNSAT.

Replay:
```sh
python3 -B rank48-public/ambient_residual_symmetry.py
python3 -B rank48-public/ambient_residual_transport.py
for m in 4 7; do
  python3 -B rank48-public/residual_sat.py --keep 0 --r 16 --lex --light-mask "$m" --light-stabilizer --budget 1500000
done
```
