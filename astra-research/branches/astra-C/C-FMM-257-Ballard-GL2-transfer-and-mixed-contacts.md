# C-FMM-257 · GL₂ continui: esclusi i trasferimenti singoli, trovati tre nuovi contatti fra i blocchi
 
Nella formula Ballard ci sono precisamente tre coppie inizialmente con una gamba condivisa: (3,10) nel modo 0, (4,6) nel modo 1, (7,9) nel modo 2, legate dalla rotazione. Tutte sono dentro T₁. Un'operazione GL₂ su una coppia equivale a rifattorizzare una matrice 2×2 di rango2 sulle altre due gambe. Per la coppia (3,10), fissa il fattore A e scrivi la matrice come B₁⊗C₁+B₂⊗C₂. Un nuovo prodotto è A⊗b⊗c, con b∈span(B₁,B₂), c∈span(C₁,C₂); nelle coordinate di queste basi, i coefficienti soddisfano **cᵗb=1**, perché il complemento abbia rango1.
 
## Nessun nuovo trasferimento verso T₂
 
Lo spazio di supporto di ciascuna gamba di T₂ è lo stesso iperpiano S (coordinate C248), A∈S. Sul piano B la restrizione del covettore che annulla S è (0,1), e sul piano C è (1,−1). Si hanno quattro casi:
 
- b,c entrambi esterni: se una formula di T₂+A⊗b⊗c usa r prodotti, almeno un suo fattore nel secondo modo è esterno a S; si proietta lungo di esso, annullando un prodotto, e nel terzo modo lungo c. T₂ rimane isomorfo perché le restrizioni delle proiezioni a S sono iniettive, mentre il nuovo termine si annulla. Dunque r≥rank(T₂)+1=13.
- b interno e c esterno: normalizza b=B₁ assorbendone la scala in c. Un automorfismo del terzo modo che fissa S manda c a C₁, riducendo al caso 0.
- c interno e b esterno: normalizza c=C₁+C₂; un automorfismo del secondo modo che fissa S manda b a B₂, riducendo al caso 1.
- b,c interni: le due direzioni sono fisse, e cᵗb=1 fissa anche la scala del prodotto. Rappresentante b=B₁,c=C₁+C₂, caso 2.
 
I tre rappresentanti hanno rango13 provato da Koszul di rango 242/73/73 oltre 240/72/72. I minori sono calcolati modulo 65521 su tensori interi e verificati indipendentemente in C256; la conclusione vale in caratteristica zero. Per rotazione copre tutte le tre coppie e ogni coordinata GL₂, non un reticolo finito. Per un trasferimento da T₂ a T₁ la formula GL₂ non cambia T₁ come tensore, quindi C215 copre ancora. Non si presume che un intero percorso di flip misti resti nella classe.
 
## Tre contatti misti raggiungibili
 
Quando c=C₁+C₂, questo è esattamente il fattore della colonna 18 nel modo 2, non solo una collinearità. I tre contatti fra i due blocchi si ottengono esplicitamente e simultaneamente via rotazione con `p=A⊗[(1−t)B₁+tB₂]⊗(C₁+C₂)` e complemento `A⊗(B₁−B₂)⊗[t C₁+(t−1)C₂]`. C250 ha verificato che queste sono le sole nuove coincidenze con gli slot immutati accessibili mediante i primi tre GL₂, e che i loro piani non si intersecano in nuove rette. Quindi ci sono nuove trasformazioni miste, non un'invarianza della decomposizione originale.
 
Un singolo GL₂ misto in quel nuovo contatto non può ridurre da solo il rango dei due blocchi ricomposti: ciascun blocco è una sottosomma di una formula aumentata minima (T₁ + colonna 18, ovvero T₂ + p), dopo rifattorizzazione dei due prodotti di contatto. Più trasformazioni miste non sono escluse. C253 verifica 343 semi ciclici misti (istogramma contatti 273 a 3, 68 a 6, 2 a 9), e 5.184 varianti distinte con un ulteriore flip intero piccolo: nessuna fusione diretta per due gambe parallele, ma molti nuovi contatti. Non è un'esclusione del percorso completo o rank22.
