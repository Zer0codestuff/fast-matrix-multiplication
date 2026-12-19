# C-FMM-134 · Riduzione compatta del caso misto W

Nel template C124, supponi sei termini polari, una sola orbita noncubica con primitivi (A,A,B), A e B indipendenti in F2, e tre cubi. L'orbita non è al livello dominante per C124: i primi due cubi hanno ordini k,k>j, con j l'ordine dell'orbita, e lo stesso residuo. Sia l<k l'ordine del terzo.

## l≤j e terzo residuo non coalescente con A: impossibile

Per l<j, la coppia pesata al livello j deve avere residuo W(A,A,B), quindi il suo punto base è A (come in C117). Moltiplicando tutto per 2^l, C117 vale per i primi cinque termini a ordini k−l,j−l e mostra che il loro residuo ha al più un fattore fuori dal piano P=span(A,B) (non occorre la parte finale C117 sul wedge). Il sesto, per cancellarlo, ha quindi direzione in P, proiettando nei tre modi al quoziente per P. Per l=j, l'identità di primo residuo è W(A,A,B)=W(D,D,H)+C³. Il difetto alternante impone D∧H=A∧B, e controllare i tre D nel piano dà esclusivamente (D,H,C)=(A,A+B,A) o (A+B,B,B). In particolare C∈P in ogni caso, e il lifting del piano della coppia ha lo stesso residuo P.

Se C≠A, prova le componenti con esattamente un fattore fuori dal piano (scegli come piano esatto quello della coppia e della sua differenza normalizzata). Le quattro matrici dei due altri fattori, una per ciascuna gamba orbitale e una per il terzo cubo, riducono a A⊗B,B⊗A,A⊗A,C⊗C. Sono indipendenti modulo2, poiché C ha componente B nonzero, quindi C⊗C ha coefficiente 1 in B⊗B. Ne segue che ciascuno dei quattro contributi pesati fuori piano è integrale individualmente; le componenti con almeno due fattori fuori piano scompaiono nella riduzione. Il cubo C contribuisce così una parte nel piano e W(C,C,z), se la correzione ha esattamente ordine l. Per C=B ne risulta una seconda deriva W(B,B,z); per C=A+B si scompone in due W più Alt. Si usa così C125, non C121.

In modo uniforme, O delle tre correzioni dell'orbita si scrive come orbita wedge effettiva + Alt(A,B,z0)+W(A,A,z1). Aggiungendo W(C,C,z) e la parte piana si ottiene
```
S = H(A,B) + Alt(A,B,z0) + W(A,A,z1) + W(C,C,z),
```
C=B oppure A+B. In entrambi i casi si assorbe la parte piana nelle due W, e nel secondo si usa W(A+B,A+B,z)=W(A,A,z)+W(B,B,z)+Alt(A,B,z). Il difetto centrale forza entrambe le W a derivata traceless (i coefficienti imponibili sono A e B indipendenti); per arrivare al rango richiesto serve tr del fattore incrementale di Alt uguale a 1. La slice polare è allora A⊗B+B⊗A e la mappa F è quella di C125. **Quindi il sottocaso C≠A è effettivamente escluso da C125**, non da C121. Il caso C=A rimane, perché le quattro colonne non sono indipendenti.

## l>j: riduzione a una cubica tridimensionale, indipendentemente dagli ordini

I tre cubi sono più profondi dell'orbita e hanno tutti la stessa direzione primitiva (primo residuo della coppia al livello l è una W che deve uguagliare un cubo). Denota con C_L il reticolo saturo del sottospazio razionale generato dai tre cubi; la sua dimensione è ≤3. La loro somma moltiplicata per 2^j è integrale e riduce al W primitivo dell'orbita, quindi il suo supporto binario include P=span(A,B) dentro la riduzione di C_L. Per estrarre l'orbita regolare, scegli le due colonne primitive indipendenti a,c e scrivi la rimanente b come loro combinazione più 2^j v, usando il wedge unità. Resta una cubica esatta sul piano Q_L=span(a,c), con scalare di valutazione −j, il cui residuo primitivo è W(A,A,B). La somma S di questa cubica di piano e dei tre cubi è integrale.

Spezza L^9=C_L⊕D_L, e scrivi a=a0+z_a,c=c0+z_c. In S la parte con esattamente un fattore fuori C_L proviene solo dalla cubica del piano. Le matrici dei due altri fattori modulo2 sono le due contrazioni indipendenti del W primitivo, precisamente A⊗B+B⊗A e A⊗A. Pertanto z_a,z_c sono divisibili per 2^j e almeno due fattori fuori C_L scompaiono nella riduzione. I termini con al più un fattore fuori C_L danno esattamente

    S = H(A,B,E) + Alt(A,B,z_a') + W(A,A,z_c'),

dove E completa eventualmente P alla riduzione di C_L e H è una cubica simmetrica arbitraria. Per giustificare l'espressione, basta derivare linearmente W(A,A,B) nei due argomenti base; nel termine interamente in C_L si combinano i tre cubi e la proiezione della cubica piana, la cui somma è integrale. L'orbita regolare sottratta ha fattori (A,B,bar v), una delle basi già contemplate sul relativo spazio U_i.

Il rango centrale di S è ≤3: solo span(A,B,E), poiché A e B sono traceless e le due correzioni aggiungono soltanto componenti A⊗A e A⊗B+B⊗A. In ogni soluzione su F2 devono comparire quindi sei o sette cubi regolari a traccia1, al più un tracefree f. Nel caso E traceless, rango(S_centrale)≤2, dunque f=0, e la differenza di slice forza tr(z_a')=1 e tr(z_c')=0. Nel caso E trace-active, la parte di F=Q+B0 di H in (V/P)⊗(V/P) è zero (l'unico contributo possibile E³ dà Q=B sulla componente E⊗E); le altre parti polari non contribuiscono lì. Quindi in quel quoziente F=f⊗f e f è determinato modulo P. Questo fornisce un test finito più piccolo rispetto alla classificazione delle valutazioni o al campionamento delle fattorizzazioni.
