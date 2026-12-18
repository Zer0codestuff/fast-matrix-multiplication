# FMM-F09. Sul residuo DPS 201, neppure congelare 13 coppie del core permette rango16

Stesso residuo intero 8-cubo e gli stessi 32 prodotti congelati di F08. Fra le 14 coppie di proiezioni binarie (A_bassa,B_bassa), si può lasciare libera **qualunque una** e preservare le altre 13. Ciascuna prova consente i coefficienti di bordo A/B e tutti i fattori C liberi, più tre prodotti completamente arbitrari. Per i **14 modi** di scegliere 13 coppie, la formula SAT è UNSAT; ogni prova DRAT è stata verificata indipendentemente da `drat-trim` (`s VERIFIED`). Dunque una soluzione intera con i 32 prodotti iniziali mantenuti dev'essere tale che su F2 non realizzi simultaneamente 13 delle 14 coppie proiettate del core noto. Questo non esclude un rango16 del residuo se si cambiano **almeno due** coppie, né un rango48 senza i 32 prodotti fissati.

## Modello e audit

Ogni coefficiente mod2 è un bit. Un prodotto di tre bit è codificato da due gate AND di Tseytin; le 512 equazioni di Brent sono parità mediante XOR binari, semplificando eventuali costanti e duplicati. I 13 prodotti noti sono distinti a livello delle coppie A/B di coda, quindi in ogni soluzione che li contiene si possono portare nelle prime 13 posizioni, lasciando disposizione libera agli altri tre. Fra gli ultimi tre si esige ordine nascosto non decrescente soltanto delle maschere A: permutarli non cambia il tensore, anche con zeri e coincidenze. Nessun altro vincolo sui prodotti extra è imposto. Un modello positivo è riprodotto esattamente nell'intero tensore binario in Python, e una fonte positiva piantata testata come regressione.

Gli input DIMACS e i certificati DRAT compressi, con SHA-256 dei contenuti non compressi nei rapporti JSON e risultati indipendenti `*.check.log`, sono tutti in `rank48-public/proofs/`. I numeri di conflitti dei 14 casi vanno da 656 a 10.200. Il controllo DRAT, non il numero di conflitti o un timeout, è la prova negativa.

Replay da questo ramo:
```sh
sh rank48-public/proofs/replay_keep13.sh
```
Solutore: [CaDiCaL 1.9.5 via PySAT](https://pysathq.github.io/docs/html/api/solvers.html), versione del pacchetto in `sat-local/vendor`. Verificatore indipendente: [DRAT-trim](https://github.com/marijnheule/drat-trim), commit registrato.

**Trasferimento a canonical.** Gli otto trasporti binari di F12 che preservano il core portano una per una le 14 coppie nell'altra versione e preservano le 512 equazioni. Dunque i 14 UNSAT di questa nota valgono anche per canonical, senza dover duplicare le prove DRAT. I trasporti sono certificati in `rank48-public/201_to_canonical_ambient_binary_transports.json`.
