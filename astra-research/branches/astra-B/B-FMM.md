# Astra B: revisione additiva, nessun cambio dei ranghi

Tutto qui è locale. Sono circuiti aritmetici esatti, non misure di runtime e non nuovi limiti superiori di rango.

## Schemi razionali rettangolari del progetto FMM

Modello: un'operazione per addizione o sottrazione binaria; una per moltiplicazione per costante razionale diversa da ±1; zero per segno isolato, alias, ordine e copia. Una scalatura comune, allo stesso operando e per lo stesso valore assoluto, è pagata una volta nel singolo fattore. I pesi razionali dei termini sono scalature sul prodotto corrispondente; i veri prodotti bilineari, uno per termine, sono contati a parte. Il modello non cattura precisione, memoria o velocità. Le strategie in tabella compilano gli stessi fattori, dunque i ranghi non cambiano. L'orientazione usata per gli output è quello duale: per un grafo binario senza input od output morti, la trasposizione cambia il numero di addizioni di `(numero output originari − numero input originari)`, senza cambiare il numero di scalature.

| Formato | Prodotti | Lineare indipendente | Shared signed-pair | Shared proportional-pair | Forest | Meta-Forest | Two-parent |
|---|---:|---:|---:|---:|---:|---:|---:|
| 13×14×14 | 1.537 | 90.235 | 27.710 | 21.079 | 17.404 | 17.090 | **17.051** |
| 14×16×16 | 2.099 | 124.633 | 35.525 | 26.836 | 22.000 | 21.716 | **21.694** |
| 17×20×20 | 3.754 | 234.040 | 57.326 | 43.466 | 36.055 | 35.732 | **35.586** |
| 21×26×26 | 7.513 | 505.783 | 101.784 | 77.133 | 66.327 | 65.976 | **65.444** |

Ultimi split: 13×14×14 = 12.716 add/sub + 4.335 scalature; 14×16×16 = 16.700 + 4.994; 17×20×20 = 28.589 + 6.997. Rispetto allo stesso compilatore signed-pair: −38,47%, −38,93% e −37,92%. Non sono confronti con il costo additivo ottimo o con i ranghi di riferimento. Base privata `results.csv` (lettura sola), contrassegnata mediante l'SHA‑256 decompresso.

Algoritmi: pair sharing dei rapporti esatti interi, poi albero orientato dai target già ottenuti, con un albero ricoprente minimo quando i residui sono prezzati in isolamento. Compilazione condivisa dei residui; l'MST non pretende di minimizzare il costo dopo CSE. Meta-forest sostituisce un residuo con uno/due helper già costruiti; Two-parent può costruire direttamente un target da due nodi anteriori. Le tabelle hash da 128 bit sono soltanto uno strumento di ricerca: la validità si ricontrolla sui coefficienti interi di ogni forma. Si contano solo helper vivi; si garantisce un DAG. I quattro `TWO-PARENTS-*.json` sono stati rigiocati da un programma separato che legge direttamente gli schemi FMMQ1. Il verifier C++ del progetto ha inoltre verificato rispettivamente 6.492.304, 12.845.056, 46.240.000 e 201.526.416 identità del prodotto matrice × matrice (oltre a tre prove non commutative per ciascuno).

Riproduzione dalla presente directory (compilatore con C++20):

~~~sh
for s in cse_ratio target_forest target_helper_forest mix_goal_gates; do c++ -std=c++20 -O3 "$s.cpp" -o "$s.run"; done
shape=13x14x14 # in alternativa: 14x16x16, 17x20x20
python3 -B rectangular_cse.py "$shape"
python3 -B rectangular_forest.py "$shape"
python3 -B rectangular_meta.py "$shape"
python3 -B rectangular_two_parents.py "$shape"
python3 -B audit_rectangular_cse.py "TWO-PARENTS-$shape.json"
~~~

Peso incorporato nei fattori mediante MCM, tracciamento del costruttore LITA con la restrizione e DAG originali: tentativi non competitivi (WEIGHT e LITA-TRACE). Nessuna dichiarazione sul vero minimo.

## Ottimizzazione congiunta delle tre mappe

I migliori circuiti Type‑B sono ulteriormente riscalati senza cambiare la topologia additiva. Per un arco `k→i` di coefficiente `c`, la scelta di ampiezze positive `g[k],g[i]` fa costare una scalatura `|c|g[i]/g[k]` (salvo unità, con cache per segnale e coefficiente). Per il termine bilineare `j` si sostituisce simultaneamente il peso `w[j]` con `w[j]/(g[L_j]g[R_j]g[P_j])`. Dove il prodotto vale unità la scalatura del termine scompare, senza cambiare un solo coefficiente del tensore. Una discesa coordinate valuta esattamente il saldo delle scalature locali e dei pesi del prodotto; non è garanzia di minimo.

| Formato | Prodotti | Add/sub | Scalature nel DAG | Scalature dei prodotti | **Lineari** | Calo vs signed-pair |
|---|---:|---:|---:|---:|---:|---:|
| 13×14×14 | 1.537 | 12.683 | 1.502 | 106 | **14.291** | 48,43% |
| 14×16×16 | 2.099 | 16.710 | 1.758 | 449 | **18.917** | 46,75% |
| 17×20×20 | 3.754 | 28.587 | 2.323 | 229 | **31.139** | 45,68% |
| 21×26×26 | 7.513 | 54.570 | 3.262 | 332 | **58.164** | 42,86% |

Il basis-lifting prima di CSE (`cse_shift.cpp`, `shifted_forest.py`) ha portato i primi due circuiti non riscalati a 16.914 e 21.667. Il tracciamento con gauge naturale di LITA porta il primo a 16.641, o a 16.345 con discesa, ma non è più il migliore. Fondere segnali esattamente proporzionali e muovere sotto-grafi per blocchi migliora ancora (valori in tabella). Le prove indipendenti sono elencate per ciascun formato in `B-FMM-STATUS.json`. L'auditor valuta tutti i nodi con coefficienti razionali, verifica l'hash del tensore sorgente, controlla il compenso di tutti i prodotti e ricalcola il budget. Il circuito base per un eventuale rilancio è identificato nei JSON (`original_certificate` o `origins`); `B-FMM-STATUS.json` elenca i migliori attuali. Per il primo formato un portafoglio di varianti, scegliendo congiuntamente le tre mappe e i pesi, migliora 15.238 a 15.194.

~~~sh
c++ -std=c++20 -O3 cse_shift.cpp -o cse_shift.run
shape=13x14x14
python3 -B shifted_forest.py "$shape" 20 100 250 # 60 160 300 per 14×16×16
python3 -B rectangular_meta.py "$shape" SHIFT-
python3 -B rectangular_two_parents.py "$shape" SHIFT-
python3 -B gauged_twoparents.py "$shape" SHIFT-
python3 -B merge_linear_signals.py "$shape" SHIFT-DAG-GAUGE
python3 -B refine_lita_gauge.py "$shape" 12 MERGE-SHIFT-DAG-GAUGE --clusters
python3 -B audit_lita_gauge.py "BLOCK-MERGE-SHIFT-DAG-GAUGE-$shape.json"
# 17×20×20: saltare i tre passi SHIFT-, passare prefisso vuoto a gauged_twoparents.py,
# quindi DAG-GAUGE (non SHIFT-DAG-GAUGE) a refine_lita_gauge.py e al certificato.
~~~

Per 14×16×16, la ricerca con funzione `c + 4·u`, dove `u` conta i coefficienti scalari con numeratore o denominatore assoluto sopra 4096, ha ridotto `c` da 19.828 a 19.142; una seconda passata con soglia 256 ha portato `c` a 18.917. Non è un vincolo duro sul massimo coefficiente. Il passaggio iniziale ha accettato temporaneamente più operazioni, ma è uscito da un minimo locale del conteggio puro.

Le passate 4096 e, per 14×16×16, 256 sono riproducibili con `refine_lita_gauge.py forma numero_passate PREFISSO --clusters --warm --reg=4096` (o `--reg=256`). Il file risultante ha prefisso `REG4096-` (o `REG256-`). Vedi i file sottostanti per il punto iniziale esatto; `write_branch_status.py` genera il riepilogo solo dopo avere rigiocato integralmente i certificati scelti.

Un limite inferiore separato: `fixed_gauge_lower.py` individua 432 cicli incompatibili a sorgenti disgiunte nel DAG finale 13×14×14 (147, 142, 143). Ogni ciclo fa pagare almeno una scalatura locale a qualunque gauge razionale su quella stessa topologia. Certificato `LOWER-REG256-REG4096-JOINT-PORTFOLIO-GAUGE-13x14x14.json`; molto sotto le 1.502 scalature locali correnti, quindi resta margine non quantificato e nessuna ottimalità dichiarata.

### Moltiplicazione eseguibile

`python3 -B eval_fmm_circuit.py NOME-CERTIFICATO.json 4` esegue davvero il DAG dei primi due fattori, applica i pesi rettificati ai prodotti, e realizza la mappa d'uscita mediante trasposizione del terzo circuito. I quattro certificati attuali hanno superato ciascuno quattro prodotti densi deterministici, su input interi e razionali, confrontati con la moltiplicazione classica. È un esecutore di riferimento in Python, non un benchmark né un sostituto dell'audit simbolico.

### Blocchi e dimensioni aritmetiche

Se ogni blocco è `b×b` e si realizza ciascuno dei `r` prodotti interni col metodo classico, in questo modello un prodotto interno costa `2b³−b²`, mentre ogni operazione lineare su un blocco costa `b²`. La nostra decomposizione batte quindi il prodotto a blocchi classico esattamente quando `(mnp−r)(2b−1) > c−mp(n−1)`, con `c` costo lineare. Per i quattro formati in tabella, rispetto alla versione signed-pair, il primo `b` che risparmia operazioni scende da 14 a **7**, da 12 a **6**, da 9 a **5** e da 8 a **4**, rispettivamente. Questo non è un benchmark e ignora movimento di dati, costo in bit delle frazioni e stabilità numerica. `block_crossover.py` riproduce il calcolo intero, con verifica anche al punto precedente.

### Crescita dei coefficienti (non uno studio di stabilità)

Il limite di triangolo a livello di termini è invariato per ogni coordinata di uscita: `Σ_j |w_j| ||u_j||₁ ||v_j||₁ |p_j[k]|` è identico prima/dopo, perché i tre fattori di gauge cancellano il peso compensato in valore assoluto. `numeric_envelope.py` lo verifica sulle quattro istanze e scrive `NUMERIC-ENVELOPES.json`. Non dimostra lo stesso comportamento numerico dei circuiti intermedi. Esempio: prima della regolarizzazione 14×16×16, la gamma di moltiplicatori nel primo DAG va da `1/497664` a `497664`; servono attenzione a crescita in bit e roundoff prima di inferire vantaggi di runtime.

## Estensioni separate: interi e campi finiti

- Un'opzione a divisioni differite restringe il gauge a segnali e coefficienti interi. Per matrici intere usa il m.c.m. `D` dei denominatori originali, scala ogni termine per il peso intero `D·w'`, ricostruisce `D·C`, e divide esattamente ogni elemento di uscita per `D`. `INTEGER-SHIFT-DAG-GAUGE-13x14x14.json` e l'analogo 14×16×16: 17.482 e 22.473 operazioni lineari intere, più rispettivamente 182 e 224 divisioni esatte all'uscita e invariati 1.537 e 2.099 prodotti. Modello distinto da quello razionale ottimizzato. `eval_fraction_free.py` verifica prodotti interi effettivi senza frazioni durante i calcoli numerici interni.
- Nei campi di caratteristica ammissibile la riduzione conserva il tensore, con gauge scelti nel campo: `MODULAR-5-14x16x16.json` dà 17.725 lineari (16.616 add/sub, 988 scalature del grafo, 121 dei prodotti); `MODULAR-7-17x20x20.json` dà 32.290 (28.554, 3.149, 587). Verifica delle forme e compenso dei pesi effettuata esattamente modulo il primo. Non sono confronti con la letteratura in tali caratteristiche.
- `MODULAR-RANK-SCAN-all.json`: sulle 55 fattorizzazioni locali attuali, nessun primo in cui tutti i denominatori restano invertibili annulla un singolo termine completo già presente. Certificazione per hash e fattorizzazione deterministica a 64 bit del contenuto dei termini, non un lower bound sul rango modulare. Le caratteristiche che dividono i denominatori non sono coperte.

## Baseline pubblica 4×4, rank 48, 201 operazioni lineari

Baseline standard dai file PLinOpt di Sidebottom: [repository primario](https://github.com/jgdumas/plinopt); per il diverso modello basis/ricorsione cfr. [Dumas, Pernet et al.](https://arxiv.org/abs/2609.12027). Copia locale `sources/201_{L,R,P}.slp`. `python3 -B slp_tools.py` prova direttamente il tensore (4.096 posizioni) e ottiene 53 add/sub + 2 scalature, 55 + 2, 89 + 0. La trasposta del terzo circuito ha 57 add/sub. Il circuito 201 non è stato migliorato.

**Ostruzione a riscalare lasciando fisso il grafo.** Assorbiamo i nodi scalari nei pesi degli archi, quindi permettiamo un moltiplicatore arbitrario nonzero λ per ogni nodo non-input: l'arco u→v col peso originario c può non costare una scalatura solo se λ(v)c/λ(u)=±1. Un ciclo con prodotto assoluto dei pesi lungo il cammino, usando gli inversi sugli archi percorsi a ritroso, diverso da 1 forza una scalatura su una delle sue sorgenti; i cicli possono passare per un nodo astratto che identifica gli input λ=1. Se gli insiemi delle sorgenti di due cicli sono disgiunti, nemmeno le scalature con cache possono pagarli con un solo risultato. Due coppie disgiunte già nei soli L e R (generati e controllati dal codice `gauge_obstruction.py`):

- L: triangolo tramite i9, h=(i9−i13) e x14=i9−h/2. Secondo ciclo via i3, o12=i2+i3, k=(i3−i7), o43=k/2−o12.
- R: triangolo tramite i8, h=(i8+i10) e y13=i8−h/2. Secondo ciclo via gli input i1 e i6 (entrambi λ=1), k=(i1−i3) e o11=i6+k/2.

Perciò le quattro scalature sono necessarie **per questa topologia** anche senza imporre i vincoli di gauge bilineare. Nel modello Z3 con esponenti −2…2 `gauge_public.py 3 2 40` è UNSAT; l’auditor `audit_gauge_obstruction.py` del certificato a cicli è indipendente da Z3, dalla famiglia di scalari e da qualsiasi bound sugli esponenti. Non è un lower bound per tutti i circuiti rank‑48. Separatamente `repair_helpers.py`, sotto eliminazione di un helper o sostituzione di due helper con un nuovo helper raggiungibile, non ha trovato risparmi; un vicinato ulteriore 3→2 con due sostituenti individualmente collegabili è negativo, ma non esaustivo; la SAT più grande per la trasposta P è terminata a timeout, non provata impossibile.

Riferimenti 3×3, separati dal 4×4: [Sidebottom, costo 55](https://arxiv.org/abs/2610.27451) e [rango 23 esatto e limite additivo ≥50](https://arxiv.org/abs/2612.19539). Il 55 da ricerca sul catalogo noto non è un limite additivo universale.
