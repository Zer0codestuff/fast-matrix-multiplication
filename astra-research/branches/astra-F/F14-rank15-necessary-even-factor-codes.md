# FMM-F14. Un eventuale rank15 binario del residuo ha codici pari in tutte e tre le modalità (replay corretto)

**Audit e correzione:** nel programma originario `running_xor` non era aggiornato durante il backtracking; i log originari non sono una prova. Il sorgente ora aggiorna lo XOR sia all’entrata, sia all’uscita, e lo ricalcola alle foglie. Il replay corretto ha chiuso le 10 orbite nonzero in ciascuno dei tre modi. La branca zero resta non risolta dopo 1,8M nodi per modo. Un modello indipendente SAT sulla sola copertura ha raggiunto il budget nel caso C, XOR=18; non è una seconda certificazione negativa.

## Enunciato certificato dal replay corretto

Nel residuo 201, in ciascun modo, se esistesse una decomposizione di rango15, lo XOR delle 15 direzioni fattore sarebbe **zero**. Vale anche per canonical per il trasporto lineare F12. Il risultato è necessario, non sufficiente; la regione a XOR zero non è stata esaurita.

Per ciascuno dei 16 piani invertibili del modo, non più di uno dei 15 fattori può annullare tutto il piano (F10). Se ce n'è uno, gli altri 14 si distribuiscono con molteplicità 2 nelle sette direzioni nonzero; se non ce n'è, le sette attivazioni devono essere almeno otto e sommano a 60. Per inversione di Walsh, le distribuzioni dovute sono fra **36** profili interi, controllati per enumerazione di otto contatori. La parità dei sette pesi è la restrizione al piano dello XOR globale delle 15 direzioni. I 192 automorfismi di F12 riducono a **10** orbite nonzero in ciascun modo. Per ciascun caso si enumerano le direzioni rispettando i profili dei 16 piani (compatibilità sui sottospazi condivisi), le molteplicità e i ranghi delle 255 slice. I modi A, B, C hanno tutti chiuso le loro dieci orbite nonzero senza coperture; la branca con XOR 0 resta limitata dal budget. Dunque un'eventuale decomposizione con 15 addendi è costituita da tre codici binari pari di dimensione 8.

File risultati corretti: `rank48-public/fano_abstract_coverage15_201_axis{0,1,2}_XOR_FIX.log`. Il programma C++ produce una riga di completezza separata per ciascuna orbita; il timeout finale nella branca 0 non annulla le conclusioni sulle orbite precedenti. Il modello `residual_sat.py --even-factors --r 15` può usare queste 24 parità, mentre su rango16 non sono imposte.

Replay:
```sh
clang++ -O3 -std=c++17 rank48-public/abstract_fano_fifteen.cpp -o rank48-public/abstract_fano_fifteen.run
for m in 0 1 2; do
  python3 -B rank48-public/prepare_fano_coverage.py "$m" --full --orbits | rank48-public/abstract_fano_fifteen.run 1800000
done
```
