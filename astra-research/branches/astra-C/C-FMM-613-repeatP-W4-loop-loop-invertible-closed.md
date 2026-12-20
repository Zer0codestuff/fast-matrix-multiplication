# C613 · Doppio P W4: tutti i due-cappi con estensioni invertibili esclusi

**Perimetro:** p7 F2 split h_out=0, doppio P grande e Q piccolo, W=4, mappe esterne φ,ψ entrambe invertibili; sia K sia L di tipo due cappi. C591/C599 escludono B diagonale e coincidenza dei piani interni. Restano i matching antidiagonali con uno o due archi. C604 esclude tre fasi a un arco e 00 a due archi. Qui si chiudono tutte le altre.

## Due archi: la star è la stessa a sinistra e a destra

Dalla C604 conserva B, M e i vettori pF_i,qF_i. Anche senza ricostruire il commutatore, le due dyadi nonstar hanno su R fattori
`a_i(r)=−H(Mr,qF_j)/N_ij`, `b_i(r)=−H(pF_i,Mr)` per i→j.
La prima è S_P(R,Y)|η_j divisa per N_ij, la seconda S_P(X,R)|ξ_i; nessuna Q o star compare in tali blocchi. S_P(R,K) meno le due dyadi esplicite deve quindi avere colonne proporzionali a b_*(k_1),b_*(k_2). C590 dà il nodo star −c₁/c₂, dunque la combinazione con coefficienti (c₁,c₂) sparisce. Dualmente (c'₁,c'₂) annulla le due righe del residuo S_P(L,R). Il calcolo usa quattro generatori r_i,s_i di R e non richiede un orientamento: M(r_i) e M(s_i) si ottengono sottraendo ai due sollevamenti i Fourier esterni. C608 verifica direttamente le due combinazioni dopo il solve Gram C602.

- **01 e 10**: 10 si scambia con 01 rinominando i moduli (cambia anche la normalizzazione γ₂). Il calcolo 01 forza n=−g/3, m=−gw/3, g³=−2w per w³=1,w≠1. Qui il primo pivot della retta comune è nonzero, e si prende q=(−g(w+1),1), p=(−g(w+1),−w−1). C606 ricostruisce il blocco W di C604: tr(WB)=0, ma tr((WB)²)−pᵗG_K p=−w(3g⁶+5g³+4)/(3g³), nonzero a g³=−2w. Lo script controlla anche entrambi i chart del pivot e ottiene [1] in entrambi.
- **11**: C608 forza gmn=w/9. C609 aggiunge la traccia sulla retta comune e forza `m=g³n`, `m²=g²w/9`. Quindi m=εg w²/3 e n=εw²/(3g²), ε∈{−1,1}. Entrambi danno g⁶+g³+1=0. Il pivot è nonzero su ogni fibra (C611 verifica [1] col pivot annullato). Con q normalizzato al secondo coordinato, l'errore del quadrato di traccia ha numeratori ridotti `−363g³w−420g³−387w−519` e `369g³w+720g³+693w+405`. Se g³=w o w² nessuno dei due numeratori è zero. I Gröbner indipendenti in ciascuna carta del quadrato danno [1].

## Un arco, fase 00: confronto diretto delle coniche

Pertanto n≠0, m=0, g=1/(9n²), secondo C602. Convenzione geometrica senza orientamento nascosto: base (r₁,r₂,[r₁,r₂]) di sl₂ sulle proiezioni K, con Gram diag(g,1,−2g). La base L ha matrici di coordinate `(G_K⁻¹G; λ,3nλ/2)`, λ²=−3/8 dal residuo Gram. Entrambi i segni di λ sono ammessi; lavoriamo formalmente coi due vincoli λ²+3/8 e w²+w+1. Valgono tr(r₁r₂[r₁,r₂])=−g e `tr(s₁s₂r)=−g det[s₁,s₂,r]`.

Ricostruisci M sui sette generatori R+X+Y dai Fourier dei sollevamenti K,L, senza imporre altro sul vero blocco misto RXY. S_P=β_P−MᵗHM. Da C590, le tre colonne sinistre su V=R+X vengono da `[C₁,C₂,Z] W_t⁻¹`, con le righe di W_t `(−1,0,0),(0,1,0),(−1,t²,−t)` e t=−g. La vera famiglia destra è quindi forzata dal solve `A_V Bᵗ=S_P|V×D`. Su W'=R+Y deve simultaneamente corrispondere (proiettivamente) a `[C'₁,C'₂,Z'] W_t⁻¹`, con Z'=-tr(s₁s₂·), e il matching di N forza la permutazione `(1,2,0)` in indici 0-based. C610 esegue tutto in Q(n)[w,λ] con le due relazioni, verifica sia il solve intero sia che i fattori destri annullino L. Con 13 minori di proporzionalità, diversi già costanti in n, la base esatta è [1]. Per esempio compare `4λ−6w−3`: imporlo zero darebbe λ²=−27/16, incompatibile con −3/8. Non presume g reale o una fase particolare di λ.

## Artefatti

C608/C609/C610/C611 JSON, C606-progress.log e script `fmm_p7_repeatP_W4_loop_{PPstar_full,trace11_star,square01,square11,single_dual}.py`. C607 mostra che usare soltanto le dyadi su R×R non aggiunge una sola equazione: i blocchi di una coda nel normale dei due piani sono tautologie. C605 è controllo 00 indipendente per la traccia lineare (01 traccia sola ridondante).

A livello globale non è un bound rank22: restano almeno un kernel di tipo scambiato nell'invertibile o mappe esterne singolari. Prossimo attacco: confronto proiettivo di due coniche direttamente su dati Gram nel caso cappi/scambiato, poi entrambi scambiati.
