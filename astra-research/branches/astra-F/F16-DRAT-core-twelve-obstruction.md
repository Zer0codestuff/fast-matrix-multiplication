# FMM-F16. Ostruzione certificata per qualunque 12 delle 14 coppie del core

Nel residuo binario 8×8×8 di F08 (32 prodotti iniziali fissati) **nessuna** decomposizione di rango ≤16 contiene 12 delle 14 coppie proiettate A-bassa/B-bassa della soluzione razionale nota. Ogni possibile soluzione deve dunque cambiare **almeno tre** coppie note. Si permettono coordinate di bordo A/B e tutti i fattori C liberi in ciascuno dei 12 prodotti prescritti, più quattro prodotti totalmente arbitrari, anche nulli (modello F09). Il risultato vale per `201` e `canonical`; non conclude sul rango del residuo senza questo vincolo, né sul rango intero globale di (M_4).

I gruppi binari di F12 contengono otto automorfismi di `201` che preservano il piano di bordo in A/B e permutano il core proiettato. Agiscono sulle 91 coppie di indici omessi; ne risultano 21 orbite. Per ciascuna orbita, una formula DIMACS è insoddisfacibile e il certificato DRAT ha passato il controllo indipendente `s VERIFIED`. L'unico rappresentante che aveva raggiunto il primo budget, (0,4), è poi stato certificato a 119.268 conflitti. Otto trasporti binari già verificati in F12 mandano il core `201` a quello `canonical`, trasferendo il verdetto.

Replay:
```sh
python3 -B rank48-public/core_omission_orbits.py
sh rank48-public/proofs/replay_keep12_orbits.sh
python3 -B rank48-public/proofs/verify_keep12_manifest.py
```
