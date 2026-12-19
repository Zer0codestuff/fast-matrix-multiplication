# C426 · Chiusura del cluster unico tripla eccezione + due cubi in p6+4

In C423 sopravvivono W=U+M dim3 con H rank≤2, oppure W dim4 con j=3. Qui chiudo entrambi. Convenzioni: cinque coppie ordinarie indipendenti, (A=β₁-Q₂-Q₃=H+R₁), (j=rankQ₂+rankQ₃). Tutti i nonordinari su D³ sono supportati su W.

## Dim W=3 e rank H≤2
Rank H è almeno2: H₀ ciclico sul piano U e H_M simmetrico sul piano M, con i supporti comuni dei due rank2 distinti e intersezione retta. Sylvester, applicato alla loro somma, dà rank≥2 (si esce di una dimensione per lato da uno dei supporti). I supporti di H (riga e colonna insieme) generano W: la parte antisimmetrica ha supporto U, e sottraendo H₀ si vede anche il supporto M. Ne segue che i due supporti 2D di H si intersecano in una retta nonzero.

Se j=1, rank A=3 e la somma H+R₁ è saturata. Scambia 2 e 3 per Q₂ rank1 con riga l₂∈O₂ e colonna r₂∈I₂. I due supporti (O₁+⟨l₂⟩), (I₁+⟨r₂⟩) di A devono avere intersezione nonzero, quindi almeno l₂ è puro21 oppure r₂ puro12 (le uniche coordinate comuni possibili sono le corrispondenti 21 e 12). Se l₂ puro21, l'unione dei supporti ignora l'arco 23, e R₁ non può usare la sola coppia consecutiva restante 31→12 sul ciclo 12,23,31 perché non ha riga 31. Tutti i nonordinari ignorano 23 perché W giace nell'unione. Contraddizione. Se r₂ puro12, dualmente si ignora 32, e R₁ non ha colonna 13 per 21→13 sul ciclo 13,32,21.

Se j=0, (1=rank(β₁-H)) e Sylvester dà d_L+d_R≤1. Per dualità uno dei supporti di H è interamente O₁ (riga); la retta comune al supporto destro e O₁ nonzero impone che quello destro sia in I₁+O₁, e anzi in I₁ più quella retta. Dunque W sta nella stella 1, e R₁ ha riga O₁ e colonna nella stella 1. Sul ciclo 12,23,31, la sola riga possibile 12 dovrebbe essere seguita da una colonna 23, assente. I nonordinari muoiono, impossibile.

## Dim W=4, rank H=4, j=3
Scambia 2 e 3 per rank Q₂=2, rank Q₃=1. I supporti di A sono (A_L=O₁+O₂+⟨l₃⟩), (A_R=I₁+I₂+⟨r₃⟩) (l₃ in O₃, r₃ in I₃). La somma rank4+rank1 è saturata, dunque W⊂A_L∩A_R. Scrivi (a,b,c,d,e,f=12,21,13,31,23,32). L'intersezione è (W=langle a,b,l₃,r₃angle) (in W ci sono una sola direzione in d,f e una in c,e).

Prendi x nonzero in span(E31,E32) che annulla l₃, e y nonzero in span(E13,E23) che annulla r₃. Sono annullati da H su entrambi i lati. Ma (A(cdot,x)
e0) e (A(y,cdot)
e0): x non annulla I₁+I₂ (i suoi due archi sono in quei bi-supporti), e y non annulla O₁+O₂. Dato che R₁=A−H ha rango1, le gambe di R₁ sono proprio (A(cdot,x)) e (A(y,cdot)) a scala, e (A(y,x)
e0). In particolare la gamba sinistra di R₁ è supportata in ⟨c,b,e⟩, dalla struttura a blocchi di A (d,f colonne di β₁, Q₂).

Scegli una matrice (Yinlangle E31,E32angle) con (l₃(Y)
e0), e considera il piano (P=langle E12,Yangle). W si restringe a P con rango2 (tramite a,l₃). La restrizione di A a P×P è zero: β₁ non ha coppia consecutiva lì, Q₂ ha riga in O₂ (ignora P), Q₃ ha colonna in I₃ (ignora P). Anche R₁ è zero sul piano, dalla gamba sinistra in ⟨c,b,e⟩. Quindi (H|_{P×P}=0). Sul cubico P³ muoiono tutte le ordinarie: gruppi 2/3 per gli stessi supporti, e R₁ per la stessa gamba sinistra. La vera traccia cubica è identicamente zero sul piano (gli archi scorrono 3→1/2 ed eventualmente 1→2, senza ciclo).

Ma la parte antisimmetrica di H forza le deviazioni centrate d ristrette a P a rango≤1. La varianza nondegenere H_M e la cancellazione delle parti simmetriche obbligano anche le medie a rango≤1. Poiché W si restringe a P con rango2, sono entrambe rette con due forme indipendenti. La quadratica nulla obbliga ciascuna retta isotropa; il contributo misto media×quadratica di d sparisce, e il prodotto di d sulla retta isotropa nonzero è nonzero. Non può essere cancellato col cubo delle medie sulla forma indipendente. Contraddizione.

Combina con C423. Si esclude tutto il cluster P₁ contenente l'unica tripla eccezione e due cubi, con gli altri due singoli puri. Non si affrontano qui le altre configurazioni di nodo.
