# C630 · Escluse le mappe nulle; conica singolare a due nodi

Perimetro: MM3 p7 F2 split h_out=0, doppio P grande e Q piccolo, W=4, kernel K,L in grafico come C503/C584. Scriviamo R=sl₂, X colonne e Y righe rispetto al blocco P da 2. La parte ordinaria ha esattamente tre P-only con g_i(P)=1 e due Q con a_Q in Y*, b_Q in X*. Le forme di ciascuna famiglia P-only restano indipendenti su V=R+X per le sinistre e su U=R+Y per le destre: i cinque vettori su ciascun lato sono indipendenti, e quozientando Y* o X* si eliminano precisamente i due Q. Non richiede mappe esterne invertibili.

## Esclusione di ψ=0 o φ=0

Supponi ψ=0, quindi L⊂R. Dalle covarianze note, per x in X sia H(K̂,Mx)=β_P(K,x)=0 sia H(Mx,L̂)=β_P(x,L)=0. La disgiunzione delle 4 covarianze implica M(X)=0. Su V×X il pairing β_P è zero e Q non appare, quindi l'indipendenza delle a_i su V forza b_i(X)=0 per tutte e tre le P. Su X×Y, invece, S_P è il pairing fisico β_P, quindi `I=Σ D_i` con `D_i=a_i|X⊗b_i|Y`. Per r∈L, nell'ordine (r,x,y), centrati e Q scompaiono, b_i(r)=b_i(x)=0, e
`T(r,x,y)=Σ g_i(r) D_i(x,y)`.
Nel vero blocco fisico questo è y r x. Siccome I e i due r della base L⊂sl₂ sono tre matrici indipendenti, i tre D_i sono nonzero e indipendenti, e le tre coppie g_i|L sono affinalmente indipendenti (in particolare distinte).

D'altra parte tutte le b_i|R annullano L. Sono quindi β_i volte lo stesso funzionale nonzero; almeno un β_i è nonzero perché le tre b_i sono indipendenti su R+Y e Y* ha dim2. Da S_P(X,R)=0 segue `Σ β_i a_i|X=0`. La mappa con tre colonne a_i|X ha rango2 perché ΣD_i è invertibile, quindi il suo kernel è precisamente la retta generata da β. Per x∈X, r∈R, l∈L, valuta ora `T(x,r,l)=0`: nessun centrato (M(x)=0), nessuna Q (tutti gli argomenti annullano Y*), e tra le P resta solo `Σ a_i(x)b_i(r)g_i(l)=0`, perché b_i(l)=b_i(x)=0. Per ogni l, il vettore `(β_i g_i(l))` sta dunque nella medesima retta. I g_i|L sono distinti, quindi β può essere supportato da un solo indice; ma allora quella a_i|X è zero, contro D_i≠0. Dualmente ψ e φ sono entrambe di rango almeno uno.

## Conica singolare (ψ di rango uno)

Per K, C₁,C₂,Z si definiscono come C590. Il rango della matrice `A_can=[C₁,C₂,Z]|V` è precisamente 1+rank ψ. Infatti le due C_i costituiscono coordinate sull'intero spazio di covarianti H(K̂,−)=0, e M|X ha rango ψ dal pairing con L̂ e la disgiunzione. Quindi rank(C_i|X)=rank ψ. Se una combinazione delle C_i annulla X, annulla su R anche la proiezione R_K (perché annulla K), dunque è multipla di Z; Z è peraltro nonzero e annulla X. Non abbiamo assunto indipendenza delle C_i su V.

Scrivi `A_can=A_P|V D` nella vera base delle tre sinistre P. Le quattro valutazioni di T*(K²,V) danno: riga i di D o è zero, o è proporzionale a `(−p²,q²,−pq)`, con (p,q)=b_i(K); vale anche quando uno dei due è zero. Inoltre la skew Fourier fornisce `b_i(K)=D_i V_K` con gli stessi V_K 3×2 della C590, poiché β_P|V×V è simmetrico e K annulla S_P a sinistra. Così le sole direzioni nonzero possibili sono ancora i tre nodi noti, anche senza invertibilità: 0,∞,−c₁/c₂ per cappi, oppure 1,ω,ω² per scambiati. Rango(D)=2 obbliga a **esattamente due nodi distinti** (una retta incontra la conica liscia in al più due punti), consentendo ripetizioni o una riga zero. Se W ha le tre righe canoniche delle tre direzioni, la colonna di `A_can W⁻¹` del nodo omesso deve svanire interamente su V.

Per il cappio 0 è consentito solo quando C₂|X=0, ∞ solo quando C₁|X=0: si legge dalla dipendenza lineare di C₁,C₂,Z, restringendo a X. I due assi non possono essere entrambi presenti, quindi la star è necessariamente uno dei due nodi e **M(X) sta in un singolo modulo Fourier**. Nel tipo scambiato il nodo omesso forza su X una delle tre direzioni discrete `−C₁+t C₂=0` con t³=1 e forza anche la precisa dipendenza interna con Z. Tutto dualizza su L quando rank φ=1.

Restano da saturare i casi rank(φ),rank(ψ)=(1,1),(1,2),(2,1), con un nodo mancante per ciascun lato di rango uno. Il replay C629 del test determinante non è necessario per l'esclusione di mappa nulla.
