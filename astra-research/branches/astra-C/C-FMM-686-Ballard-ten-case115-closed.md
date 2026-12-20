# C686 · Ballard decuple 115 chiuso: completati tutti i 306 residui

**306/306** classi dopo i crivelli C410/C411 per le 1.144.066 decuple della formula Ballard S2fix fissata. Dunque ogni sottosomma di 10 dei 23 prodotti ha rango ordinario 10 su C, e a maggior ragione su Q. Con C413 e i conteggi precedenti, una ricompressione di **una singola sottosomma** della formula fissata verso rank22 deve coinvolgere almeno **11** prodotti. Non è un lower bound globale rank22, né una nuova formula. L'ultimo decuple 115 ha la prova seguente, indipendente dai calcoli esplorativi dei commutatori di larghezza due C679–C682.

## Primo scambio e coloop forzato

C660, modo 1: la slice rank1 effettiva si include con lo scambio di basi di C655. Rank9 implicherebbe core shiftato 5×6×6 rank≤8. La forma lineare arbitraria a del core è quella di C660 (x,y,z,t,u sono le cinque variabili); righe top 0,1,3 e colonne destre 3,4,5 danno zero. La colonna 4 è però esattamente z·e₂, quindi un **secondo scambio** la include come termine e la rimuove, lasciando rank≤7. La sua rimozione aggiunge shift γ_j z soltanto alla riga 2 nelle cinque colonne residue.

Le tre uscite top sono concise per ogni a: la somma delle tre colonne del blocco top restituisce (0,x+z+t,y+u) e la prima riga non è mai identicamente zero. Fissa una base top di tre termini e proietta via quei tre output, lasciando il bottom invariato. Sugli ingressi delle due colonne destre rimanenti il tensore è già tutto bottom, quindi il blocco
```
x+γ3 z     t+γ5 z
y          u
-x         -u
```
deve avere rango≤4. Il flattening ha rango5 se γ₃≠0 (C685, minore −γ₃), perciò γ₃=0. Il blocco bottom ha allora flattening di rango4 nella modalità delle cinque variabili centrali, con immagine W=span(x,y,t+γ₅z,u). Qualunque scelta di tre termini con proiezioni top indipendenti lascia quattro termini la cui parte centrale genera esattamente W, poiché fattorizza tale blocco di rango4. Quindi ogni termine che può essere escluso da almeno una base top ha la parte centrale in W.

Valuta a n=(0,0,1,−γ₅,0) nel kernel di W. La parte top non è zero (la mappa centrale→A top è iniettiva per ogni a, recuperando t,u,a,y,x,z dalle sue sei entrate), dunque almeno un termine deve appartenere a **ogni** base top, cioè essere un coloop. Un coloop fornisce una slice top rank1: si prende la forma che annulla tutti gli altri output top. L'unica possibile direzione rank1 top è la prima riga: per un coefficiente ℓ sulle tre righe, la somma delle colonne è ℓ₁(x+z+t)+ℓ₂(y+u), mentre l'ultima colonna è (ℓ₀+ℓ₁)t+ℓ₂u. Per proporzionalità una delle due deve vanire; se va a zero l'ultima con ℓ≠0, la prima colonna restante (x+u a scala) non è proporzionale alla somma. Quindi resta solo ℓ₁=ℓ₂=0, e la prima riga è rank1 soltanto se **a=u+κt**. C'è esattamente un coloop e la sua proiezione ha prima coordinata nonzero.

La valutazione in n è allora un solo prodotto rank1, con prima riga nonzero. Sulla prima riga questo impone γ₅≠0; confrontando la terza riga top con essa si ottiene κ=0, e confrontando la seconda γ₅=1. Nel bottom, la riga 2 forza γ₀=0,γ₂=−γ₁. Quindi il coloop è fissato dal primo output t(−e₁+e₂) e dalla valutazione in n: la sua forma di uscita è (1,1,γ₁,0,0,0). Rimuovilo e rimuovi la riga 0 ora nulla: rimane rank≤6.

## Ultimo core

La direzione di input e₁+e₂ del residuo è un'ulteriore slice rank1, precisamente (z+t−u) sull'output della riga 1 originaria. Scambiala e rimuovila ⇒ rank≤5. Scrivi w=z+t e s,r,p,q per i quattro input rimanenti, γ=γ₁. Le cinque uscite, con B forma lineare arbitraria in s,r,p,q, sono
`(x+u)s+(w-u)B,; xp+w(q+γr),; (y+u)s-ur,; yp+uq,; -(x+u)s-xp-uq`.
C685 rigioca queste identità direttamente sulla matrice di C660, senza usare il crivello di commutazione.

Se le cinque uscite sono concise, rank≤5 imporrebbe che il loro spazio di slice fosse generato da punti rank1. Per un vettore k di coordinate sulle uscite, proietta le quattro forme in x,y,u,w modulo w−u. Sulle colonne s,r,p,q esse diventano:
`(k₀−k₄)x+k₂y+(k₀+k₂−k₄)u, (γk₁−k₂)u, (k₁−k₄)x+k₃y, (k₁+k₃−k₄)u`.
Per una slice rank1, o la seconda e la quarta sono nulle (spazio dim3), o tutte proporzionali a u, quindi k₀=k₁=k₄ e k₂=k₃=0 (una retta). Dunque span rank-one≤4, assurdo. Deve quindi esistere una relazione sinistra: le forme proiettate annullano congiuntamente solo k∥(1,1,0,0,1) se γ=0, e non annullano alcun k nonzero se γ≠0. Per la vera relazione, la somma degli output 0,1,4 è (w−u)(B+q), quindi **γ=0 e B=−q**.

Elimina il primo output che è dipendente. Il core fisso è 4×4×4, e la Koszul p=1 sulla dimensione A ha rango **16** con un minore 16×16 di determinante 1 (C684, rigiocato dal match di matrici in C685). Cinque termini permetterebbero al massimo 15. Contraddizione finale. Rank9 è impossibile per il decuple 115, chiudendo il censimento.

## Limiti e prossima pista

Il risultato riguarda soltanto la sostituzione di una sottosomma dei 23 prodotti fissati. Non esclude rank22 fuori da quel centro, né una ricompressione con 11 o più prodotti. Prossimo attacco indipendente: costruire il primo crivello esatto delle 11-uple (1.352.078 concrete) e una mappa delle eccezioni, poi provare ricompressioni sui residui prima di estendere la barriera.
