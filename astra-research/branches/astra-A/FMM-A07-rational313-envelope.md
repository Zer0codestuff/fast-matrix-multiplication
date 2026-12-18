# A07. Rigidità per cambi di base nei gruppi originali: 7×7×9 a 313 prodotti

Si fissi il certificato Wells su Q con sha256 `4bdc625fef884f2482ab077787e9ebb4f5cba2eee77f1631fd43a18e9d92ef9a`. Per ciascun modo k raggruppare i termini con fattore proporzionale nel modo k; gli altri fattori di un gruppo costituiscono due liste B_g,C_g. Nell'involucro della corrispondente proiezione a due fattori inserire **tutti** i prodotti B_g[x]⊗C_g[y], non solo quelli appaiati nella decomposizione originale.

| Modo fisso | Colonne | Determinante minore mod 65521 | mod 65537 |
|---|---:|---:|---:|
| A | 343 | 2116 | 34986 |
| B | 327 | 33521 | 38522 |
| C | 359 | 45229 | 20008 |

Entrambe le coppie coefficienti–primi sono ammesse: tutti i denominatori originari sono 1,3,9. La prima costruzione sparse per colonne, la seconda per minori selezionati con eliminazione di righe, e il ricalcolo dei minori con una terza routine producono margini di rango identici. Le righe di tutti i sei minori sono serializzate nel JSON. Non si presume che un candidato trovato solo mod p sia un'identità su Q.

## Lemma

Supponi che i tre involucri abbiano colonne linearmente indipendenti. Prendi una partizione in blocchi disgiunti di termini originali; ogni blocco può fissare un modo qualsiasi, ma tutti i termini nel blocco devono avere la medesima direzione in quel modo. Per ciascun blocco cambia liberamente base nei due fattori restanti conservando la stessa matrice di gruppo (cambi inversi trasposti). Dopo **tutti** i cambi, le tre proiezioni a due fattori hanno ancora 313 colonne indipendenti.

Fissata una proiezione, un blocco il cui modo fisso è escluso vive in uno dei sottospazi B_g⊗C_g appena certificati; le sue colonne trasformate sono indipendenti e rimangono nel suo sottospazio, anche se il blocco usa soltanto una parte del gruppo originario. Blocchi disgiunti dello stesso gruppo usano sottoinsitemi disgiunti delle basi originarie, e quindi sottospazi tensoriali disgiunti. Per gli altri blocchi il modo fisso appartiene alla proiezione: il cambio conserva esattamente lo span dei loro vecchi prodotti proiettati. La comune famiglia di involucri certifica l'indipendenza fra tutte queste componenti. Pertanto non si può eliminare un termine con una dipendenza in **nessuna** delle tre coppie, e in particolare non si può ottenere fusione per doppia coincidenza.

Vale per cambi combinati anche nei tre modi diversi se i blocchi di partenza sono disgiunti. Non è un lower bound per il tensore, non esclude sovrapposizioni di gruppi o creazione di nuovi gruppi. Completezza solo per quel vicinato del certificato 313.

Riproduzione dal ramo A:
```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B fmm_a07_envelope.py ../../../.local/ref/matmul/7x7x9_m313_Q.json new-minors.json
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B fmm_a07_envelope.py ../../../.local/ref/matmul/7x7x9_m313_Q.json unused --verify FMM-A07-rational313-envelope-minors.json
```
