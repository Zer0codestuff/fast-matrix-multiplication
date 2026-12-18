# C-FMM-47 · Quanto devono essere densi i semi graduati per arrivare sotto n^(5/2)

Estende il pilot C46 in un **teorema asintotico**, con cancellazioni arbitrarie e orbite di ogni lunghezza. Indicizza righe/colonne da un gruppo abeliano finito G di ordine n su un campo di caratteristica coprima con n che contiene i caratteri di G. La coniugazione per i caratteri diagonali dà il grado p alla variabile `X_(p,i)=X_(i,i+p)`, e analogamente Y,Z. La moltiplicazione trilineare MM_n ha n³ coefficienti non nulli, uno per (p,q,i):

```
X_(p,i) · Y_(q,i+p) · Z_(-p-q,i+p+q).
```

Considera qualsiasi decomposizione ottenuta come somma di orbite di tensori decomponibili sotto questa azione (riusare la stessa orbita è consentito), eventualmente con orbite fisse. Per l'orbita j di lunghezza m_j, ciascun vettore del seme ha al più k_{A,j}, k_{B,j}, k_{C,j} coordinate non nulle **in ciascun grado** del proprio fattore. Allora è necessario

```
Σ_j m_j^(3/2) sqrt(k_{A,j} k_{B,j} k_{C,j}) ≥ n³.
```

Con R=Σ_j m_j numero di termini e uno stesso massimo k nei tre fattori,

```
                    R ≥ n^(5/2) / k^(3/2).
```

In particolare i semi monomiali per grado non possono dare esponente <5/2, neppure con cancellazioni illimitate fra orbite, e alternare orbite corte/lunghe non elude il conto. Per arrivare a R=O(n^(9/4+ε)) occorre k=Ω(n^(1/6−2ε/3)); per R=O(n²) occorre k=Ω(n^(1/3)). Nessun vincolo per decomposizioni non chiuse in orbite o con semi completamente densi. Questa barriera del modello graduato non è un bound generale su ω.

## Prova: copertura dei coefficienti veri

Una decomposizione esatta deve coprire ciascun coefficiente vero almeno una volta sul supporto. Cancellare spurii fuori dal supporto è lecito e non aiuta la copertura. Consideriamo una singola orbita di lunghezza m. Sia S il suo stabilizzatore nel gruppo duale. Poiché il seme è decomponibile, ogni elemento di S scala ciascun fattore individualmente (il prodotto degli autovalori è 1). Tutti i gradi attivi di un dato fattore restringono quindi allo stesso carattere di S: stanno in un coset dell'annullatore di S, di cardinalità `n/|S|=m`. Perciò ogni fattore ha al più m gradi attivi. Trasformare il seme con caratteri cambia solo scalari delle coordinate, non il suo supporto: l'intera orbita può coprire solo gli indici coperti dal seme.

Siano A_p, B_q, C_r i sottoinsiemi dei singoli indici di coordinata nei gradi del seme. Fissa l'indice intermedio x=i+p. Definisci

```
P_x = {p : x−p ∈ A_p},   Q_x = {q : x ∈ B_q}.
```

I paia (p,q) compatibili con A,B sono al più |P_x| |Q_x|. Se imponiamo anche C, per ogni r=−p−q attivo ci sono al più k_C scelte di q, perché serve `x+q ∈ C_r` e allora p è determinato. Sono al più m gradi attivi r. Dunque l'orbita tocca al più

```
Σ_x min(|P_x| |Q_x|, m k_C)
 ≤ sqrt(m k_C) Σ_x sqrt(|P_x| |Q_x|)
 ≤ sqrt(m k_C) sqrt((Σ_x |P_x|)(Σ_x |Q_x|))
 ≤ m^(3/2) sqrt(k_A k_B k_C).
```

Le somme in parentesi sono semplicemente il numero totale di coordinate non nulle di A e B del seme, al più m k_A, m k_B. Sommando sulle orbite dà il teorema; m_j≤n dà il corollario sul rango. Non si presume monomialità dei coefficienti o assenza di cancellazione, soltanto l'azione a gradi sulla decomposizione.

## Il conto di copertura è localmente ottimo

Sia G=H×H con |H|=t, n=t². Usa un seme one-hot interamente supportato sui gradi e indici

```
f(p)=(-p1-p2,0),     g(q)=(-q1,q1),     h(r)=(0,-r2),
```

ossia `A_p={f(p)}`, ecc. Allora `x=f(p)+p=(-p2,p2)`, dunque per essere corretto occorre e basta q1=p2: sotto questa condizione `h(-p-q)=(0,p2+q2)=x+q`. Ci sono n t=n^(3/2) coefficienti corretti nel seme, raggiungendo esattamente il bound con k_A=k_B=k_C=1 e m=n. Il seme ha anche n²−n^(3/2) spurii: il fatto che la copertura sia ottima **non** è un algoritmo per MM. Se si cerca una barriera più alta nel modello sparso occorre usare la geometria di cancellazione, non soltanto contare toccati veri.
