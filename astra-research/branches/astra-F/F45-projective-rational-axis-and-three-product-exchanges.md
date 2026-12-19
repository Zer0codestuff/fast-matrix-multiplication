# FMM-F45. Nessuna uscita con flip elementari nei quattro assi razionali DPS201

**Solo Q.** Sulle quattro curve rank48 esatte di F37, in ogni punto razionale del parametro, inclusa l'infinità proiettiva, in cui tutti i 48 prodotti hanno limiti finiti e nonnulli, non ci sono due fattori proporzionali nello stesso modo. Un flip elementare richiede proprio un fattore comune dopo riscalamento; quindi questa via non rilascia gli ancoraggi e non conduce a un candidato intero. Non si escludono curve miste, modifiche con più prodotti o altre componenti rank48.

Per ciascun fattore, prendiamo un denominatore comune per le coordinate razionali e cancelliamo il MCD polinomiale di tutto il vettore invece di valutare coordinate con poli singoli. Ne risulta un vettore proiettivo con coordinate polinomiali senza zeri comuni. Due fattori sono collineari precisamente alle radici comuni dei minori 2×2; calcoliamo il loro MCD in Q[t], e verifichiamo il coefficiente direttore del vettore primitivo per t=∞. Questa scansione è completa, non un campionamento. Ogni asse ha 28 incidenze proiettive, 14 ciascuna a due parametri singolari; riguardano soltanto coppie interne al residuo. In tutti gli otto casi il parametro non dà un limite individuale finito per ciascuno dei 16 prodotti residui. Nessuna collisione generica o coinvolgente un'ancora.

La stessa assenza di fattori proporzionali puntuale vale nei 15 rappresentanti pubblici verificati del catalogo locale e nei quattro testimoni di F37. Per quei 19 testimoni abbiamo anche verificato tutte le triple di termini. Nessuna tripla ha un fattore di Kruskal di rango 2 in due modi: ciascuna ha almeno due modi di rango 3, e nel terzo le coppie sono indipendenti. Dunque la somma dei ranghi di Kruskal è almeno 8 e la sua decomposizione in tre addendi è essenzialmente unica. Lo stesso vale già per una coppia, la cui somma dei ranghi di Kruskal è 6. Questo esclude sostituzioni esatte rank-preserving su due o tre termini in quei testimoni; il controllo sulle triple non è dichiarato per l'intera curva.

Replay:
    python3 -B rank48-public/residual_public_rank16_axis_collisions.py
    python3 -B rank48-public/rational_rank48_small_exchange.py

Risultati: rank48-public/4x4x4_48_201_rank48_rational_axis_projective_collisions.json e rank48-public/rank48_small_rational_exchange_screen.json.
