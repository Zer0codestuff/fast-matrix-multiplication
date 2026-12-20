# C543 · Rafforzamenti del test anchor: quadrato singolo e residuo nonconciso

Usiamo definizioni C536, `k=r−d+1`, t=d−1, `X=T(x)` di rango k, e `Π_X` la doppia osservazione fuori blocco. Indica con Z=im Π_XT, m=dim Z, e V₀=ker Π_XT, e=d−m. La scelta x sarebbe ottenuta da una base duale di r fattori; quindi k addendi accesi, supporti precisamente riga e colonna di X, e al più t spenti. (Si possono aggiungere addendi formalmente nulli al totale se il rango ipotetico è minore; il bound non cambia.)

## Un solo quadrato è sufficiente anche senza raggiungere la soglia di rango

Se Z è generato da m vettori rank-one parziali contenuti in Z, i minori 2×2 dei due rettangoli sono polinomi quadratici nelle coordinate y di Z. Se la loro span contiene `ℓ(y)^2` per un funzionale nonzero, tutti i punti rank-one parziali sono in `ℓ=0` e dunque non generano Z. Equivalentemente, nel kernel lineare dei minori, ricomponi il vettore dei monomi come matrice simmetrica; un vettore nonzero nel kernel comune di tutte tali matrici fornisce un quadrato nella span dei minori. Quando m=t, il presupposto di saturazione è automatico. Il test non richiede ottenere `rank G > dim Sym²(Z) − m`.

## Dicotomia per m=t−1 (e bound generale)

Sia q il rango della famiglia di proiezioni fuori blocco dei t addendi spenti. Allora `m≤q≤t`. Su V₀ i coefficienti dei t addendi spenti prendono valori in un nucleo di dimensione al più t−q. Ne segue che esiste un sottospazio `V'⊂V₀` di dimensione ≥`e−(t−q)` che contiene x e su cui **tutti** gli addendi spenti hanno coefficiente zero. Dopo restrizione al supporto k×k e normalizzazione con X, le matrici T(V') sono simultaneamente diagonalizzabili: i k addendi accesi costituiscono basi di ambo i lati, e X ha tutti i k coefficienti accesi. Per concisione nella prima modalità, la dimensione di questa famiglia è precisamente dim V'. Se R è un upper bound sulla dimensione di un sottospazio semisemplice commutante dentro `T(V₀)X⁻¹`, si ottiene `q≤t−e+R=m−1+R`.

In particolare se `m=t−1` e l'intera local pencil e=2 non è semisemplice (o, più in generale, q=t è escluso da noncommutatività/semisemplicità di T(V₀)), allora q=m. I proiettati rank-one parziali devono allora stare in Z e generarlo pur nella presenza di un addendo eccedente. Basta il singolo quadrato qui sopra. Più in generale, quando tutti i semisemplici locali sono scalari, R=1 e q=m anche con più difetto. L'argomento è una condizione necessaria, non un assioma di genericità.

Nota: e=d−m conta dimensioni di **slice**, non numero di colonne nominali. Per una verifica simbolica, i pivot per X, Π e il quadrato vanno protetti da rami di zeri; valutazioni in F_p sono solo scout.
