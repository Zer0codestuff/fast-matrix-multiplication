# C-FMM-106 · Continuazione 2-adica: tre poli e quattro poli semplici nel settore ciclico k=4

Consideriamo ancora una ipotetica formula razionale 22 con quattro orbite esterne di lunghezza3 e dieci cubi fissi. Scriviamo "ordine del polo" per l'opposto della valutazione 2-adica negativa del tensore semplice. Le prove usano il fatto che il rango F2 è 23, e la rigidità tracefree delle quattro orbite di C100; non usano le scansioni di cataloghi come lower bound.

## Esattamente tre termini polari

Se i tre termini fossero tutta un'orbita ciclica, dopo normalizzazione al livello di valutazione minima si avrebbe una somma nulla di tre tensori semplici ciclicamente coniugati. Questo è impossibile. Su F2 una somma di due tensori semplici distinti è semplice soltanto se differiscono in un solo fattore proiettivo; due ruotati ciclici o sono identici (nel qual caso la somma di tre rimane nonzero), o hanno al massimo un fattore uguale. Pertanto i tre termini sono tre cubi fissi.

Al livello polare più profondo, non possono esserci tre cubi primitivi che si annullano: se le direzioni differiscono, i rispettivi cubi sono indipendenti, per il lemma standard di separazione con forme lineari (già un prodotto di due forme isola uno dei tre, e una terza può essere scel­ta nonzero sulla stessa direzione). Se due o tre direzioni coincidono, la somma binaria di tre nonzero è ancora impossibile da annullare. Quindi i due ordini maggiori sono lo stesso k, il terzo è j<k. Mostriamo che j=1 è impossibile.

Normalizza le direzioni dei due cubi più profondi sullo stesso pivot unità dopo la riduzione modulo2 (lo stesso pivot esiste per cancellazione). Moltiplicando la somma polare per 2^k, il terzo termine è 2^(k-j) volte un cubo primitivo. I primi due coincidono con segno opposto modulo 2^(k-j); come in C91, le direzioni coincidono separatamente fino a quell'ordine. Al livello k-j, la somma normalizzata dei primi due è una derivata cubica, cioè un multiplo di a³ più W(a,d). Per cancellare il cubo semplice del terzo termine, d deve essere parallelo ad a, e il terzo cubo primitivo deve avere la stessa direzione a modulo2. Infatti, se d è trasversale, l'insieme dei primi fattori del tensore di derivata ha dimensione2 (il suo flattening ha rango2); non può essere un cubo. Dato che i vettori sono normalizzati allo stesso pivot, d ha quella coordinata zero, quindi è nullo modulo2. Ne segue che i primi due vettori differiscono soltanto da 2^(k-j+1) in avanti.

Se j=1, i primi due vettori normalizzati differiscono per un multiplo di 2^k; il terzo differisce dal primo per un multiplo di 2. Nella somma dei tre cubi primitivi pesati (il terzo con 2^(k-1)), i termini quadratici e cubici in queste differenze scompaiono modulo 2^(k+1). Dividendo per 2^k si ottiene ancora una sola W(a,d), più un eventuale cubo sulla stessa direzione che si assorbe in d, dunque rango≤3 modulo2. Gli altri 19 termini regolari darebbero al più 22 prodotti, contraddizione. **Quindi con esattamente tre poli devono essere tre cubi e avere ordini k,k,j con k>j≥2.**

## Quattro poli semplici: l'unica orbita polare più un cubo è esclusa

Se tre dei quattro sono una singola orbita polare e il quarto un cubo, al primo livello il ciclo di tre prodotti deve sommare al cubo. Su F2 ciò è possibile solo se le tre direzioni primitive coincidono già. Se le tre direzioni sono indipendenti, il flattening ha rango3; se due coincidono e una no, il flattening della terna W ha rango2; se sono tre direzioni distinte in un piano, ponendo la terza a+b si espande come W(a,b)+W(b,a), che ha ancora flattening di rango2. Anche il cubo polare deve quindi avere la stessa direzione a. Essendo i poli semplici, normalizzando i quattro termini primitivi allo stesso pivot e dividendo per 2 resta una sola derivata W(a,d), più l'assorbibile a³: la simmetria ciclica fa sì che i tre coefficienti derivati in ciascun modo coincidano. Il contributo ha rango≤3, i rimanenti 18 termini regolari danno al più 21, contraddizione. Non si presume questo assorbimento per poli misti di ordine maggiore.

## Quattro poli semplici tutti cubi: una condizione molto stretta, ma non una chiusura

Quattro cubi primitivi con residuo somma zero devono essere quattro copie della stessa direzione o due coppie di direzioni. Infatti ogni insieme di al più quattro direzioni cubiche distinte è indipendente (un prodotto di tre forme le separa). Il primo caso lascia soltanto una W di rango≤3 e fallisce; nel secondo restano due tangenti W(a₁,w₁), W(a₂,w₂), sei cubi regolari e dodici termini noncubici tracefree.

Ponendo t_i=tr(a_i), s_i=tr(w_i), l'identità binaria diag(B)=B(I,·) impone un difetto comune h=s₁a₁+t₁w₁=s₂a₂+t₂w₂. Se h=0, entrambi tangenti hanno slice centrale zero e il rango9 è impossibile. Se qualche t_i è zero, la relativa slice è h⊗h e la somma delle due slice ha rango al più2 (anche la seconda vive nello span di h e di una sola altra direzione); fallisce il rango9 con sei cubi. Quindi t₁=t₂=1 e la somma delle slice vive nello span di a₁,a₂,h, con matrice

    [ s₁  0  1 ]
    [  0 s₂  1 ]
    [  1  1  0 ].

Per arrivare a rango9 occorrono rango3, tutte le sei altre slice di cubi attive e indipendenti modulo questo spazio, e s₁≠s₂. Dopo un riordino, il contributo universale dei quattro poli è quindi K=a₁³+W(a₁,h)+W(a₂,h), con a₁,a₂,h indipendenti. C105 enumera esattamente i 343 prodotti nonzero su F2³×F2³×F2³: K ha **rango5** (nessuna somma di ≤4 e testimone esplicito di 5), ma **non** ammette una decomposizione ciclica di lunghezza≤5 (si enumerano i cubi e le orbite cicliche). Ciò dà una forma necessaria per un nuovo rank23 F2 *non necessariamente* ciclico, non una contraddizione: combinando 5+6+12 si raggiunge 23, compatibile con il noto minimo.

**Portata:** rimangono i tre cubi con ordini almeno (3,3,2), i quattro cubi semplici di questo tipo, e poli in numero o ordini maggiori. Non si è dimostrato che esista alcuna formula razionale 22.
