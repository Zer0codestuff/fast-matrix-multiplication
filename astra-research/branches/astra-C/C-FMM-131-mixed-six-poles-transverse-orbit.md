# C-FMM-131 · Un'orbita e tre cubi: escluse tutte le orbite primitive sulle tre direzioni di un piano

Nel caso di sei termini polari, una sola orbita noncubica più tre cubi, con i supporti Cartan C124 integrali e saturi, **la riduzione delle tre forme primitive dell'orbita non può consistere nelle tre distinte direzioni binarie di un piano**. Vale a qualunque ordine; i tipi rimanenti sono W (due direzioni uguali) e totalmente coalescente. Nessun nuovo campione numerico: riconduciamo all'esclusione binaria C125.

## Separare l'orbita senza perdere l'ordine

Sia j≥1 l'ordine polare dell'orbita e a,b,c i tre fattori primitivi integrali. Il wedge fissato è una unità, quindi il determinante dei tre fattori in U_i saturo è d'ordine j. Se le tre direzioni binarie sono distinte e dipendenti, a,b sono una base parziale satura e c=α a+β b+2^j v con α,β unità. Assorbi α,β in a,b e nello scalare orbitale; ora c=a+b+2^j v e la parte regolare è un'orbita O(a,b,v) con wedge fissato (si assorbe lo scalare unità residuo in un fattore). Il resto dell'orbita è una somma pesata di tre cubi nel piano esatto P=span_L(a,b), usando O(a,b,a+b)=(a+b)^3−a^3−b^3. Quindi i tre cubi polari sommati a questa somma di piano danno un tensore simmetrico integrale.

## Possibili ordini

Se l'orbita è al livello più profondo, il suo residuo è una somma di tre cubi distinti su P. Per indipendenza di ≤6 cubi, devono esserci tutti e tre gli altri cubi al medesimo ordine j, con le tre direzioni di P.

Se l'orbita non è al livello più profondo, vi sono necessariamente due cubi a ordine comune k>j, stessa direzione (tre residui cubici binari non possono cancellarsi). Sia l≤k l'ordine del terzo cubo; in realtà l<k. Se l≤j, la coppia deve ridurre al livello j come una W(D,D,L), eventualmente nulla. Se l=j, il difetto alternante della diagonale dell'identità O(A,B,A+B)=W(D,D,L)+C³ impone L multiplo di D, quindi il lato destro è somma di al più due cubi e non coincide con i tre cubi indipendenti di P. Se l<j, questo argomento si applica senza C³.

Resta k>l>j. Al livello l il terzo cubo deve avere la direzione comune D: la W proveniente dalla coppia può uguagliare un cubo solo quando è un cubo sulla stessa direzione. Moltiplicando per 2^j, l'intera somma dei tre cubi è integrale. L'argomento lineare e quadratico di C107, **prima** di ogni vincolo centrale, dice che il suo residuo è d D³+W(D,D,L)+ε W(E,E,D), con ε∈{0,1}. Uguagliando i tre cubi di P, il difetto diagonale forza L+ε E multiplo di D. Il caso ε=0, o ε=1 ma il totale esprimibile in due cubi, è impossibile. Resta esattamente ε=1 e D,E,D+E sono le tre direzioni di P. Se m è l'ordine della differenza normalizzata (cubo meno profondo meno primo), ε=1 equivale a l−j=2m; la direzione primitiva della differenza è E. Necessariamente m≥1.

## Controllo dei fattori fuori piano

Se tutti e tre i cubi hanno ordine j e direzioni distinte in P, scrivi i fattori p_i+z_i per un complemento stabile di P. La parte esattamente lineare fuori P dell'integralità è Σλ_i p_i⊗p_i⊗z_i. I tre p_i⊗p_i sono indipendenti modulo2, dunque λ_i z_i è integrale per ogni i. Le parti con almeno due z_i svaniscono modulo2 perché val(z_i)≥j. 

Per k>l>j, prendi un pivot binario su D che annulli E, e un'altra coordinata t, nulla su D e unitaria su E; il pivot è comune ai tre fattori coalescenti. Le proiezioni di piano sono rappresentate dai valori t_1,t_2,t_3. Le differenze t_3−t_1 e t_3−t_2 hanno valutazione m; t_2−t_1 ha valutazione k−l+m. Infatti C107 per la somma moltiplicata per 2^j dà la relazione δ=−rη+termine di valutazione ≥k−j, con r d'ordine k−l. Poiché t vede E, le valutazioni esatte seguono. Poni q(X)=Π(X−t_i), q'_i=q'(t_i). Per ogni i, val(λ_i q'_i)=−j (usando i tre ordini).

Siano p_s=2^jΣλ_i t_i^s, s=0,1,2. Sono integrali dalla somma riscalata, anche se una delle tre direzioni di riferimento non ammette questo pivot (non serve per ricavare i momenti dei tre cubi coalescenti). Posti e_1=Σt_i,e_2=Σ_{i<j}t_i t_j, il polinomio 

    P(X)=p_0(X²−e_1 X+e_2)+p_1(X−e_1)+p_2

soddisfa P(t_i)=2^j λ_i q'_i: è la formula di inversione Vandermonde, perché P(t_i) elimina gli altri due valori. Tutti i P(t_i) sono unità, dunque P è invertibile nell'algebra L[X]/q (il determinante della moltiplicazione è il prodotto P(t_i), unità). Se z_i è qualunque coordinata trasversa a P, i tre momenti μ_s=Σλ_i z_i t_i^s sono integrali perché sono coefficienti con esattamente un fattore fuori piano. Lo stesso polinomio di Lagrange con μ_s al posto di p_s dà U(t_i)=λ_i z_i q'_i, quindi z_i=2^j (U/P)(t_i) con U/P in L[X]/q. I momenti λ di qualunque polinomio integrale in tale algebra hanno ordine al più j, perché si riducono a 1,t,t² e i p_s sono integrali. Di conseguenza ogni termine con almeno due fattori trasversi è divisibile per 2^j, e scompare.

In entrambi i casi la cubica residua è dunque la somma di una cubica arbitraria H in P e di W(A,A,L1)+W(B,B,L2)+W(A+B,A+B,L3). Per il caso coalescente questo segue perché, nel termine con una sola coordinata trasversa, le tre matrici A⊗A,B⊗B,(A+B)⊗(A+B) generano proprio le due-gambe simmetriche di P, anche quando i tre valori primitivi originari coincidono. A e B sono traceless, quindi H non modifica la slice centrale e il difetto di questa costringe le tre tracce derivative uguali. La necessità di rango centrale≥2 forza che valgano 1. Riscrivendo W(A+B,A+B,L3) si arriva a W(A,A,U)+W(B,B,V)+Alt(A,B,L3)+H. In F2 qualunque cubica H di P è somma W(A,A,h1)+W(B,B,h2) con h_i in P (le quattro coordinate danno i quattro monomi). Assorbendola in U,V, che rimangono traceless, si ha **esattamente** il modello C125, già escluso in 4.608 radicali orientati. La scelta della quarta orbita è esattamente la base (A,B,bar v) del suo slot wedge, già enumerata.
