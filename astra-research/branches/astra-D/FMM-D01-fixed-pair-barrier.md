# D01 — modulo 3: distanza da qualunque riscrittura integrale del Wells 313

Per il **preciso** schema Wells 313 su Z[1/3] per ⟨7,7,9⟩ (SHA-256 4bdc625fef884f2482ab077787e9ebb4f5cba2eee77f1631fd43a18e9d92ef9a), un algoritmo integrale della stessa forma con 313 termini deve differire, **dopo ogni riallineamento dei prodotti**, in almeno **16 prodotti** e **20 singole direzioni di fattore**. Il limite vale anche per coefficienti in Z_(3): razionali con denominatore coprimo a 3. I cambiamenti si misurano sulle linee dopo primitivizzazione e riduzione modulo 3 e quindi implicano altrettanti cambiamenti delle linee razionali. Non riguarda una ricerca senza vincoli sul rango e non dimostra che 313 su Z sia impossibile.

## Prova e certificato

Non si riduce modulo 3 lo schema razionale: 3 non è invertibile. Per ogni singolo vettore, si liberano i denominatori e si divide per il MCD delle coordinate; si riduce modulo 3 il **vettore intero primitivo**, non nullo. La linea ottenuta è indipendente dalla scelta di un segno o da un riscalamento razionale rappresentante la stessa linea. Ogni direzione primitiva occupa con ciò un punto proiettivo su F₃.

Scelta una coppia di gambe, P è lo span in F₃ delle 313 coppie di partenza u_r⊗v_r (o VW/WU). S è lo span delle fibre del vero tensore lungo la gamba lasciata libera: per UV si fissa un indice (k,i) dell’uscita e la fibra è ∑_j e_(i,j)⊗e_(j,k). Si costruiscono:

| Coppie fissate | Rango P | Rango P+S | Dim. immagine di S nel quoziente | Coppie da cambiare almeno |
|---|---:|---:|---:|---:|
| VW | 303 | 313 | 10 | 10 |
| WU | 296 | 312 | 16 | 16 |
| UV | 296 | 310 | 14 | 14 |

I ranghi sono calcolati in due implementazioni indipendenti (eliminazione per colonne con due maschere ternarie a bignum; eliminazione densa per righe). Per ogni riga esistono inoltre esattamente d=10/16/14 separatori lineari F₃. Sono duali a d fibre dichiarate e si annullano su **tutti** i 313 prodotti tensoriali precedenti. Il verificatore del certificato li controlla soltanto con prodotti scalari interi modulo 3, senza usare eliminazione, CAS o NumPy. I supporti massimi sono 126, 105, 90 equazioni rispettivamente.

In qualunque nuovo schema a coefficienti integrali o 3-locali, prima si può normalizzare ciascuna direzione lasciando un coefficiente scalare 3-locale; dopo riduzione un termine può anche diventare nullo. L’immagine delle fibre del bersaglio nel quoziente per P deve essere generata dalle immagini delle nuove coppie. Una coppia in cui entrambe le direzioni sono rimaste le stesse contribuisce zero; ogni coppia cambiata aggiunge al massimo una dimensione. Precisamente questo prova le tre soglie. Il migliore caso per trovare almeno 40 incidenti coppia-fattore è raggruppare gli incidenti a due per direzione individuale, quindi servono almeno 20 cambi di direzione. La soglia WU richiede almeno 16 termini modificati. Consentire più termini permette di pagare il debito con le aggiunte: con q nuovi termini e tutti i 313 vecchi mantenuti, servono almeno q≥16. Per q aggiunti, i limiti sulle coppie sostituite diventano prudentemente max(0,d−q).

**Uso e limite:** esclude la riparazione con sole riscalature; è più ampio della non-integralità di 38 singoli prodotti, perché perfino permettere di ricostruire da zero un’intera gamba non basta se le altre due non cambiano in abbastanza termini. Vale nello stesso modo dopo una trasformazione del tensore invertibile modulo 3, quando si applica ai due schemi il medesimo cambio di base. Non esclude trasformazioni globali con denominatori di 3 o percorsi che cambiano almeno 16 termini, non dice che quei minimi siano raggiungibili, e non dice nulla di nuovo sul rango asintotico.

Riproduzione dalla directory del ramo:
- python3 -B obstruction_fixed_pairs.py ../../../.local/ref/matmul/7x7x9_m313_Q.json
- python3 -B dual_fixed_pairs.py ../../../.local/ref/matmul/7x7x9_m313_Q.json fixed_pairs_313_dual.json
- opzionale per rigenerare il duale: stessa seconda riga, con fixed_pairs_313.json invece del duale, e argomenti --generate --out un_nome_nuovo.json (richiede NumPy).
