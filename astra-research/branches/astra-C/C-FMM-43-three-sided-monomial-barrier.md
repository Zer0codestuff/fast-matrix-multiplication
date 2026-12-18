# C-FMM-43 · Perché l'interleaving C42 su tre lati non può essere un semplice shift monomiale

La barriera esatta senza tensore interno è la nota proprietà dei gruppi abeliani di Cohn–Umans, Lemma 3.1 di [A group-theoretic approach to fast matrix multiplication](https://arxiv.org/abs/math/0307321). Qui è formulata per **tutte** le coordinate di un tiling monomiale simultaneo, anche con una valutazione di degenerazione e un tensore interno di convoluzione. Il punto utile per C42 è il corollario con fattore interno, non una nuova barriera generale per il rango di MM.

## Modello

La sorgente ha basi etichettate da sottoinsiemi X,Y,Z di un gruppo abeliano G; ha coefficiente sorgente non nullo **sse** x+y+z=S. Un embedding manda ogni variabile bersaglio a un solo monomio di base sorgente moltiplicato per uno scalare o serie di Laurent non nulli, senza sommare termini. Vogliamo come bersaglio `MM_(I,J,K)⊗R`, con supporto interno R⊂U×V×W. Supponiamo R conciso sui tre insiemi, i tre grafi di proiezione bipartiti connessi, e che due coordinate interne fissate determinino al più una terza nel supporto (vale per convoluzione multivariata ordinaria o troncata non degenere; la connessione va controllata della singola primitiva).

Le coordinate e le valorizzazioni sono completamente arbitrarie:

```
X_(i,k)(u) in X, Y_(k,j)(v) in Y, Z_(j,i)(w) in Z,
xweight_(i,k)(u), yweight_(k,j)(v), zweight_(j,i)(w) in Z_interi.
```

Per tutte le terne esterne i,j,k accoppiate e (u,v,w)∈R, la somma delle coordinate sorgente è S e la somma delle valutazioni è zero. Qualunque altro coefficiente che raggiunge S deve avere valutazione positiva per sparire; non può annullarsi per cancellazione, perché la mappa è monomiale. Il caso esatto (senza serie) è il sottocaso pesi tutti zero.

**Risultato:** necessariamente

```
               |I| |J| |K| max(|U|,|V|,|W|) ≤ |X+Y+Z|.
```

Per coordinate in una scatola polinomiale di lunghezze N_{X,l},N_{Y,l},N_{Z,l}, il lato destro è al più `∏_l (N_{X,l}+N_{Y,l}+N_{Z,l}−2)`. Per la convoluzione ciclica su G è al più |G|. In particolare non basta cambiare origine dei singoli blocchi, trasportare interi tensori interni di convoluzione e assegnare pesi per far sparire le cuciture: il volume cubico esterno è moltiplicato da almeno la maggiore dimensione interna. Non è un lower bound per preencoder che sommano monomi, supporti sorgente più strutturati, più sorgenti con cancellazione, o STPP.

## Dimostrazione

Le equazioni sui cicli validi obbligano a potenziali separati:

```
X_(i,k)(u)=α_i−β_k+x_u,
Y_(k,j)(v)=β_k−γ_j+y_v,
Z_(j,i)(w)=γ_j−α_i+z_w.
```

Per esempio sottrai i_0 da i e tieni k,j e (u,v,w) fissi: X_(i,k)(u)−X_(i_0,k)(u) è l'opposto della differenza corrispondente su Z. Quindi è indipendente da k e da j; uguaglianza fra differenze collegate da ogni arco u–w. Il relativo grafo connesso rende la differenza indipendente anche da u,w. Analogo per j e k. La stessa prova vale per le valutazioni, che vivono in un gruppo additivo. Rimangono `x_u+y_v+z_w=S` (e somma delle valutazioni interne zero) per le terne interne valide.

La chiave `α_i+β_k+γ_j+x_u` è iniettiva su I×J×K×U. Infatti, se collide con quella di i',j',k',u', scegli terne valide (u,v,w) e (u',v',w'). Considera i due incroci

```
X_(i,k')(u),   Y_(k,j')(v'),   Z_(j,i')(w');
X_(i',k)(u'),  Y_(k',j)(v),    Z_(j',i)(w).
```

Entrambi hanno somma delle coordinate S, per l'uguaglianza delle chiavi. Se qualche indice esterno è diverso, entrambi sono falsi per disaccoppiamento di indici. Se gli esterni coincidono ma u≠u', entrambi sono falsi per l'unicità della terza coordinata interna. La somma **delle due valutazioni** è zero, perché i potenziali esterni si cancellano e le valutazioni interne sono quelle delle due terne valide; impossibile che entrambe siano positive. Infine la chiave è in X+Y+Z a meno di una costante: prendi il termine X_(i,k0)(u), Y_(k,j0)(v0), Z_(j,i0)(w0) e assorbi i termini fissati. Ruota i tre ruoli per ottenere max(|U|,|V|,|W|).

## Corrispondenza con la via costruttiva

La guardia è dell'ordine giusto per il modello monomiale: usa G=(Z/I)×(Z/J)×(Z/K)×G_inner, scegli il potenziale esterno in una delle prime tre coordinate indipendenti e il supporto di R nel fattore G_inner quando R è un restringimento di quella convoluzione. La condizione di somma zero equivale allora alla coincidenza sui tre indici esterni **e** sul tensore interno. Questo usa |I||J||K||G_inner| posizioni, cioè il classico prodotto in cifre separate, non una scorciatoia asintotica. Ne segue una direzione precisa per cambiare modello: occorre almeno sommare canali con cancellazioni reali, oppure trovare una sorgente il cui grafo di supporto non sia tutto l'iperpiano additivo. L'antichain unilaterale C42 non trasferisce da sola il guadagno ai tre lati.
