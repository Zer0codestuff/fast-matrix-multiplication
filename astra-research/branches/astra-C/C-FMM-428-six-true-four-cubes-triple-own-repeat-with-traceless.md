# C428 · Una tripla eccezione ripetuta da un cubo, due cubi puri e un cubo traceless: esclusione

Nel ramo p6+4, F split, supponi un cubo davvero traceless (z³) e tre altri cubi centrali; quattro contributi centrali, di cui la tripla eccezione e uno dei cubi sullo stesso nodo 1, gli altri due singoli sugli assi 2/3. Le correzioni sono quelle di C343, (H=γ H_mathrm{ciclico}(d)+κm²), con κ≠0 (somma dei pesi del nodo 1 nonzero, normalizzata a 1). In aggiunta un solo cubo su D³, z³. Il cubo traceless non modifica alcuna slice diagonale.

## Indipendenza nonostante il cubo traceless
Se il kernel sinistro delle cinque ordinarie avesse dimensione2, sarebbe tutta la compressione O₁ (le slice 2/3 sono pure). In tal caso H(O₁,·)=β₁(O₁,·) è iniettivo e H ristretto a O₁×O₁ è zero. La parte antisimmetrica ciclica, nondegenere sul piano d, forza le deviazioni d su O₁ a rango≤1. Per l'iniettività combinata su O₁, la forma m e questa eventuale unica forma di d sono nonzero e indipendenti. La quadratica nulla sarebbe la somma di due quadrati indipendenti, con quello di m a coefficiente κ≠0: impossibile. Duale per il kernel destro. Dunque le cinque coppie sono indipendenti anche con z³.

## rank H≤2
Allora m∈U (supporto centrato 2D) e tutti i contributi nonordinari eccetto z³ su D³ sono sostenuti su U. Le normali di C343 si ottengono senza usare la cubica: rankH=1 implica j=0 e tutte le correzioni locali nella stella 1 con R₁ in O₁×I₁; rankH=2 implica j=1 e U interno 12/21, R₁=13⊗31. Prendi le due slice con primo argomento E12/E21 ed ultimi due esterni, e proietta X×Y modulo la diagonale. Le ordinarie sono al più diagonali (come C347/C351, perché le coppie pure dei vertici 2/3 sono orientate O_i×I_i e R₁ pure); le nonordinarie locali vedono al più gli archi 13/31 esterni e non possono contribuire alle voci incrociate. Il solo z³ non dà le due vere direzioni indipendenti.

## rank H=3
C343 dà j≤2, con j=0 impossibile. Chiama a,b,c,d,e,f gli archi 12,21,13,31,23,32.

### j=1
Come C343, dopo scambio 2 e 3, Q₂ è coppia pura b⊗a, e il supporto comune W di H è (A_L=langle a,c,bangle) oppure (A_R=langle b,d,aangle). Assumi W=A_L (l'altro è duale). Tutti i nonordinari locali ignorano e,f; R₁ ha riga A_L, colonna nella stella 1. Le coppie del vertice 2 sono b⊗a, e⊗f; quelle del vertice 3 hanno supporti d,f e c,e.

Nella slice con primo argomento E23 e ultimi due nella stella 1, la riga d può essere fornita dalle ordinarie solo nelle colonne c,d: R₁ non ha riga d; il gruppo 2 non può usarla; nel gruppo 3 i termini con forma centrale valutata in E23 danno d⊗c, e quelli con E23 nella gamba destra pongono la gamba sinistra in colonna d. La vera riga-colonna d⊗a forza quindi (z(E23)z(E31)z(E12)
e0).
D'altro lato (T(E23,E23,x)=0) per ogni x. Le nonordinarie locali ignorano E23; le ordinarie possono dare al più una forma nello span di d,f: il gruppo 2 usa e una volta e ha f nell'altra gamba, il gruppo 3 usa e nella destra e d/f a sinistra; le altre coppie non possono vedere E23 due volte. Pertanto (z(E23)^2z) sta nello span di d,f. Contraddice z(E12)≠0. Duale per W=A_R.

### j=2
Come C343, Q₂,Q₃ entrambe rank1 e manca e oppure f da entrambi i supporti A_L,A_R (che contengono W e R₁); assumi e. Le quattro coppie dei due vertici sono normalizzate come in C344, con una di ciascun gruppo contenente f come suo fattore, e le condivise non vedono e. Ora (T(E23,E23,x)=0) implica che (z(E23)^2 z) sia proporzionale alla forma f: ogni ordinaria che vede e ha f nell'altra gamba, il cubico locale ignora e, R₁ pure. Quindi nella slice E23 ristretta alla stella1 z³ si annulla comunque (o z(E23)=0, oppure z puro f). Si rigioca integralmente C344, che nella stessa slice conclude un supporto comune impossibile.

Questa configurazione non permette rank22. Nel sottoramo con un cubo completamente traceless resta soltanto il nodo ripetuto diverso da quello dell'eccezione; col nodo ripetuto assente le direzioni distinte si escludono C347.
