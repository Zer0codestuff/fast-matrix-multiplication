# FMM-F13. Nessuna decomposizione transitiva e nessuna coppia di orbite libere da 8

Ambito: il residuo binario 8×8×8 delle 32 moltiplicazioni congelate di DPS 201, quindi anche canonical per il trasporto F12. Il gruppo di azione è **quello dei 192 automorfismi verificati**, non un gruppo completo del tensore asserito. Per ogni schema effettivo si richiederebbe la presenza di 16 prodotti nonzero; non si assume che gli schemi reali debbano essere simmetrici.

## Una sola orbita di sedici è impossibile per qualsiasi sottogruppo dei 192

Se un sottogruppo agisce transitivamente su 16 termini, un suo 2-Sylow agisce ancora transitivamente: l'indice dello stabilizzatore è una potenza di 2 e lo stabilizzatore intersecato col 2-Sylow non può avere ordine superiore alla componente 2-adica dello stabilizzatore originario. Ogni 2-sottogruppo è coniugato in un 2-Sylow del gruppo dei 192 (ordine 64). Quindi basta esaminare le coppie (H,K) di sottogruppi con [H:K]=16 e ordini 16,32,64 per H, mod coniugio. I 96 casi al computer sono 14 + 55 + 27 rispettivamente.

Un tensore semplice fisso sotto K ha i tre fattori singolarmente fissi: siamo su F2, dove non c'è alcun altro scalare nonzero che li possa riscalare. La somma dell'orbita è l'immagine del tensore semplice sotto la somma lineare delle 16 azioni dai rappresentanti delle coclasse H/K. Ho verificato una condizione più debole: il target deve appartenere all'immagine di questa mappa sull'**intero prodotto tensoriale** dei tre spazi fissi. In nessuno dei 96 casi vi appartiene. Ogni esclusione è certificata da una forma duale che vale 1 sul target e 0 su tutti i generatori espliciti dell'immagine. Non serve risolvere un sistema cubico per questa conclusione. I certificati sono in `rank48-public/4x4x4_48_201_transitive_ambient_orbit_rank16.json`.

## Due orbite libere da otto sono impossibili per qualunque sottogruppo d'ordine 8

Fra le 25 classi di sottogruppi di ordine 8, il target non appartiene all'immagine della traccia di gruppo in 17; le restanti 8 hanno immagine di dimensione 64. In ciascuna delle otto, si enumerano esattamente tutti i semi di orbite **libere** di tensori semplici, scegliendo un rappresentante via minimi successivi nei fattori A,B,C e mantenendo solo stabilizzatore banale. Per ciascuna classe risultano tra 2.065.876 e 2.066.616 semi, con 1.526.980 o 1.609.056 sindromi distinte. La traccia è compressa in 64 coordinate di pivot iniettive sulla sua immagine; non è uno sketch rischioso. Nessuna coppia di sindromi somma al target, test con complemento e tabella ordinata. Nel file `rank48-public/4x4x4_48_201_rank16_pair_eight_orbits_results.json` i casi sono tutti chiusi, non budget esauriti.

L'effetto su un eventuale rank16 è soltanto escludere queste forme simmetriche. Restano le azioni non transitive con altre partizioni, inclusi alcuni casi con orbite fisse o da due, e tutti gli schemi asimmetrici. I due casi SAT globali di F12 includono tutto questo.

## Replay

```sh
python3 -B rank48-public/residual_orbit_trace_search.py
python3 -B rank48-public/residual_transitive_orbit.py
clang++ -O3 -std=c++17 rank48-public/orbit_pair8_search.cpp -o rank48-public/orbit_pair8_search.run
python3 -B rank48-public/residual_orbit_pair8.py
```


## Forma 8+4+4 e involuzione eccezionale

È esclusa anche la partizione **8+4+4** per ciascuna delle 25 classi di sottogruppi d'ordine 8. Si enumerano tutti i semi canonici delle orbite 8 e 4 (stabilizzatore rispettivamente banale e di taglia 2). Si congiungono le somme di due 4-orbite nel quoziente della traccia, poi si ricerca nell'immagine compressa iniettivamente (al più 64 bit) una 8-orbita che completi esattamente il target. I report di tutti i 25 casi sono in `4x4x4_48_201_rank16_orbit_sizes_8_4_4_results.json`. Replay: compilare `orbit_mixed8_search.cpp` e lanciare `residual_orbit_mixed8.py`.

Fra le sei classi di involuzioni, la sola per cui il target non giace nell'immagine di I+g ha due coppie di coordinate scambiate per ciascun modo e quattro coordinate singole fisse, dopo un cambio binario esplicito. Proiettare il tensore sulle coordinate singole annulla la somma di ogni coppia orbitale. Nel quoziente 4×4×4, il tensore residuo è **esattamente il tensore di moltiplicazione 2×2**, verificato in un sistema di unità matriciali sulle 64 equazioni. Dunque una decomposizione invariante sotto questa involuzione deve avere ≥7 termini fissi ([rango 7 di Winograd](https://research.ibm.com/publications/on-multiplication-of-2-2-matrices)); se ha 16 termini, il numero di fissi è pari, quindi ne richiede almeno **8**. I dati sono `exceptional_involution_Tate_4cube.json`, `exceptional_involution_M2_isotopy.json`; il replay dell'isotopia è `python3 -B rank48-public/exceptional_tate_is_matmul2.py`. I tentativi SAT con scelte esplicite di Strassen / 8 prodotti elementari nel quoziente sono ricerca limitata, non ostruzioni generali.
