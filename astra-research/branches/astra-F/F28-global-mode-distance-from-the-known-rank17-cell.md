# FMM-F28. Distanza binaria dall'orbita rank17, anche lasciando liberi due interi modi

Per il residuo F08, una decomposizione binaria a **16 prodotti tutti nonzero** non può conservare come multinsieme 13 dei 17 fattori C di uno schema della nuova orbita rank17, neppure sostituendo senza vincoli tutti i fattori A e B. Dato il trasporto ambientale verificato delle permutazioni di modo, la conclusione vale separatamente nei tre modi. È una necessità di distanza, non un lower bound globale.

**Copertura.** Un eventuale rank16 ha una slice leggera in una delle orbite 4 o 7 di F12. Dopo questa normalizzazione si enumerano le immagini delle liste C del seme rank17 nei trasporti certificati di F24. Restano 192 liste C di partenza per la maschera 4 e 88 per la maschera 7. Una lista da 16 che conserva almeno 13 elementi è ottenuta togliendo (k\le4) occorrenze e inserendo (k-1) nonzero. L'enumerazione ricorre su tutte le scelte, tenendo esattamente otto attivi sulla forma leggera. I tagli anticipati (rank delle slice, distanza di rango dagli idempotenti F27, finestre nilpotenti F19) sono solo condizioni necessarie.

**Certificato di scarto.** Per una lista C proposta, ogni slice che attiva esattamente tanti prodotti quanto il suo rango è tight: i fattori A/B attivi devono essere nonzero e stare nei rispettivi spazi colonne/righe di quella slice. Si intersecano esattamente gli spazi delle slice tight che toccano ciascun termine. Nei 36.672 e 10.864 candidati conteggiati (con molteplicità possibile tra trasporti) il processo trova almeno un A o B che sarebbe forzato a zero. Il filtro binario non pretende di eliminare una fattorizzazione di 15 prodotti mascherata con termine nullo; i termini inseriti sono nonzero per il problema enunciato.

Replay:
```sh
n=4x4x4_48_201
clang++ -O3 -std=c++17 rank48-public/residual_C_code_local_repair_tight.cpp -o rank48-public/residual_C_code_local_repair_tight.run
for c in 4 7; do
  python3 -B rank48-public/prepare_C_code_local_repair.py "$n" "$c" tight > "rank48-public/residual_C_code_local_repair_tight_201_$c.in"
  rank48-public/residual_C_code_local_repair_tight.run 4 10000 1 < "rank48-public/residual_C_code_local_repair_tight_201_$c.in"
done
```

## Estensione esatta a sei sostituzioni

Il massimo si rafforza da 12 a **10 fattori in comune per ciascun modo separatamente**: ricerca esaustiva con k≤6, usando 4 e 22 semi dalle orbite dello stabilizzatore (maschere 4 e 7). Scartati 40.152 e 137.044 candidati che passano i tagli di codice; 11.602.430 e 54.467.244 visite. Tutti forzano un fattore A o B nullo. Si evita la ridondanza per lo stabilizzatore certificato; il contatore di candidati precedente usava meno quozienti. Replay:
```sh
for c in 4 7; do
  python3 -B rank48-public/prepare_C_code_local_repair.py 4x4x4_48_201 "$c" tight canonical | rank48-public/residual_C_code_local_repair_canonical.run 6 20000 1
done
```
