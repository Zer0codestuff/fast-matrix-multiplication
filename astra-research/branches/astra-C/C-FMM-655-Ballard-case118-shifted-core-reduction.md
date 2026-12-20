# C655 · Ballard 118: scambio simultaneo di tre slice rank1 e due carte rank5

Il tensore decuple ha forma concisa 7×6×6. Le tre slice 0-based 2,4,6 sono rank1 indipendenti, direttamente sulle matrici esatte (C650 inoltre fornisce l'atlante). In ogni estensione rank9 di slice-space, scambiale simultaneamente con tre elementi della base rank-one: lo span dei termini deve contenere interamente lo slice-space e lo scambio di basi conserva l'insieme rank-one. Le altre sei dyadi devono quindi generare, modulo le tre note, un core 4×6×6 di rango ≤6. Con x,y,z,t per le slice 0,1,3,5, e a,b,c forme lineari arbitrarie che sono gli shift lungo 2,4,6, il core è

```
0     x   z     0   0   -c-x-z
0     0   0     x   z   c
0     y   b     0   0   0
y-x   0   z-b   y   z   -x-z
a-y   a   t     0   0   0
y-x   0   0     y   t   -t-x
```

La concisione sinistra manca solo se a=y,b=t: risolvi il kernel sinistro con le colonne 3,4 (indici 0-based), poi 0 e 1,2. Sul piano x=y il determinante è sempre zero e si ha il kernel sinistro fisso (1,1,−1,−1,0,0). Se una decomposizione di rank6 è concisa su entrambi i lati, entrambe le basi di termini sono invertibili e il determinante è un prodotto delle sei forme centrali: almeno una sparisce sull'intero x=y, quindi deve esistere un **kernel destro comune** su x=y. Se la destra non è concisa lo stesso kernel comune esiste globalmente. Risolvendo il kernel destro sul piano tramite righe 5,1,0,4, è necessario `a-x≡0mod(x-y)` o `c+x+z≡0mod(x-y)`. Si ottengono le tre carte A,B,C di C654; i test esatti di commutazione dell'aggiunta danno rispettivamente a=y, e (c=-x-z) oppure già a=y,b=t. La carta C non si chiude con aggiunte perché manca concisione sinistra.

## Esclusioni delle carte nonconcise

**C (a=y,b=t).** La sinistra ha due righe uguali (2,4). Se c=−x−z, il blocco su righe 0,2,1,5 e colonne 1,2,3,4 è esattamente il tensore 2×2 MM (due copie della matita generica [[x,z],[y,t]] sulla diagonale), rango 7: impossibile al rank6. Se c+x+z nonzero, la destra è concisa (si risolve il kernel comune da righe 2,5,0), dunque la sua immagine 6D deve essere generata da rank1. Per k∈C⁶, considera i cinque componenti di M k come forme in x,y,z,t. Se (k₁,k₂)≠(0,0), la componente riga 2 è y k₁+t k₂, nonzero. Affinché tutte siano proporzionali, la differenza righe 3−5 impone k₂+k₄=k₅, riga 5 impone k₀=−k₅, e somma righe 0+1 impone k₃=k₅−k₁. Quindi k₅≠0, e normalizzato a 1, k₁ e k₂ sono forzati dai coefficienti x,z di c. Ne segue al più una retta fuori dallo spazio k₁=k₂=0, che ha dim4. Span rank-one≤5, contraddizione.

**A∩B nonconcisa a destra, a=y,c=−x−z.** Se b=t è già C. Altrimenti la sinistra è concisa e si deve generare la sua immagine 6D con punti rank1. Elimina colonna 5 come dipendente (relazione −col₀+col₃+col₄+col₅=0). Per una combinazione sinistra ℓ, le colonne 0,3,4 sono rispettivamente (y−x)(ℓ₃+ℓ₅), xℓ₁+y(ℓ₃+ℓ₅), z(ℓ₁+ℓ₃)+tℓ₅. Se ℓ₃+ℓ₅≠0, la proporzionalità forza ℓ₅=0 e ℓ₁=−ℓ₃; se ℓ₃+ℓ₅=0, il confronto di col 3 e4 forza ℓ₁=0. In tutti i casi ℓ₁+ℓ₃+ℓ₅=0, quindi span≤5. Contraddizione.

## Carte con entrambi i lati concisi
A rimane a=y,b≠t,c≠−x−z. B rimane c=−x−z,a≠y. Nel primo caso e₀, nel secondo (0,0,0,1,1,1), sono il kernel destro su x=y. In entrambi, la loro immagine per M generico è (y−x)u con u=(0,0,0,1,0,1), e il kernel sinistro fisso dà `ℓᵗM=(x−y)vᵗ` con v=(1,1,0,1,0,0). Se la formula a rank6 esiste, la base di termini è una diagonalizzazione simultanea, e il termine individuato (a meno di scala) è esattamente `(y−x) u vᵗ` (anche se il fattore x−y avesse più molteplicità, le due identità individuano uno spazio vettoriale di coordinate comuni; il caso generico di ciascuna carta ha nullità comune 1). Sottrarlo riduce il rango a ≤5 e produce una matita a 5×5. I test su questo sottocore sono in corso. Non si dichiara ancora un'esclusione del decuple 118.
