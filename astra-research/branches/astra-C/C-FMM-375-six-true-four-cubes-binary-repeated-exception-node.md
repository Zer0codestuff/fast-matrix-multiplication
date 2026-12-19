# C375 · p6+4, binaria con il proprio nodo cubico ripetuto: riduzioni rank3

Dopo C357/C359, per l'unica eccezione a due tracce restano F diagonale e quattro cubi con tre nodi, uno ripetuto. Qui il ripetuto è **il nodo dell'eccezione**. I tre nodi sono le tre coordinate Fermat. L'eccezione deve essere su una di esse (le correzioni di uscite cubiche portano solo quadrati puri, mentre l'uscita nonzero w dell'eccezione è associata a λ²). Normalizza su 1, con slot `cyc(P₁+u,P₁+v,w)`. I due cubi sul nodo 1 hanno pesi δ₁+δ₂=1 e deviazioni −w+m, −w−(δ₁/δ₂)m, con δ₁δ₂≠0, mentre gli altri sono P₂,P₃. Allora sulla slice 1
`H=v⊗w+w⊗u+w⊗w+κ m⊗m,quad κ=δ₁/δ₂≠0`.
Il contributo su D³ dei cubi ripetuti è −w³−3κwm²+τ m³, e quello dell'eccezione ha polinomio diagonale 3uvw.

## Indipendenza ordinaria
Nel kernel sinistro K delle cinque ordinarie, le slice 2/3 forzano la compressione uscente di 1. Le equazioni quadratica e cubica su K sono
`w(u+v+w)+κm²=0,quad 3uvw−w³−3κwm²+τm³=0`.
Se w|K=0 allora m|K=0 e H(K,·) è al più una retta. Altrimenti la prima equazione impone m=0 su ker(w|K), quindi m è proporzionale a w sul lineare K. Allora la prima equazione lega u+v a w, e la seconda lega uv a w², quindi u,v sono proporzionali a w su K (radici di un polinomio quadratico a coefficienti costanti nel suo campo delle funzioni). Ancora dim H(K,·)≤1. Dal pairing traccia nondegenere segue dim K=1; dualmente a destra. Quindi si riottengono le cinque coppie indipendenti e
`A=β₁−Q₂−Q₃=H+R₁,quad rank A=2+j, j=rank Q₂+rank Q₃.`

Se m∥w, la struttura è esattamente quella di C331 (solo coefficienti diversi di w²/w³): dopo l'indipendenza, la prova per supporti di C331 si applica senza usare il coefficiente del quadrato per i ranghi2/1. Anche il coefficiente di w² zero è ammesso, perché v⊗w+w⊗u resta di rango2 quando u,v indipendenti da w. Restano m,w indipendenti.

## Inverso sul piano comune
Se H ha rango3, i suoi supporti sono (U_L=langle v,w,mangle), (U_R=langle u,w,mangle), ed entrambi contengono (S=langle w,mangle). Nel pairing inverso di H, con primo argomento nel supporto destro e secondo nel sinistro, la restrizione a S×S è
`diag(0,κ⁻¹)`
nella base (w,m): si inverte il blocco [[0,1],[1,1]] tra (v,w) e (u,w), più l'elemento κ. In particolare il pairing su S ha radicale comune sinistro+destro nonzero e rango1. Un pairing 2×2 con diagonale zero in **qualunque** base, cioè puramente off-diagonale, non può avere entrambe queste proprietà: o almeno una voce nonzero dà radicali non coincidenti (o zero), o le due voci zero danno rango0.

Se j=2, rank A=4 e A=H+R₁ è saturata. Pertanto il pairing inverso di A, ristretto a U_R×U_L, coincide con quello di H (i due supporti sono somme dirette, matrice diagonale a blocchi). In particolare la stessa condizione vale su S.

### rank H=3, j=2
Se un solo Q_i ha rango2, A ha i blocchi di due vertici distinti e i suoi supporti si intersecano proprio nel piano dei due archi interni fra quei vertici. Quello è S, e il pairing inverso di A in tali due coordinate è off-diagonale: ciascuna coordinata occupa righe/colonne in due blocchi opposti. Contraddizione.

Resta rank Q₂=rank Q₃=1. Ponendo a=12,b=21,c=13,d=31,e=23,f=32, il supporto riga di A è (langle a,c,l₂,l₃angle), con l₂ su (b,e), l₃ su (d,f). Il supporto colonna è (langle b,d,r₂,r₃angle), con r₂ su (a,f), r₃ su (c,e). La loro intersezione è somma diretta delle soluzioni sui due gruppi (b,c,e) e (a,d,f); ognuno ha almeno una retta. Se l'intersezione dim2, coincide con S e queste due rette formano una base con pairing inverso di A puramente off-diagonale: sul primo gruppo le forme sinistre stanno in ⟨c,l₂⟩ e le destre in ⟨b,r₃⟩, con nessuna coppia inversa corrispondente; sul secondo vale il duale. Contraddizione. Se l'intersezione dim≥3, C343 prova che manca e oppure f su entrambi i lati. Assumi e assente. Applica la stessa slice E23 di C344: i nonordinari muoiono (tutte le loro forme su D stanno in U_L+U_R, che ignora e), le coppie uniche 2/3 contenenti f muoiono, e la restrizione R₁' al piano star1 è forzata nel solo blocco I×O, con O=span(a,c), I=span(b,d). La proiezione è iniettiva su entrambi i supporti A, quindi su U_L,U_R e S. Ora A' è invertibile, con blocchi incrociati O×I e I×O, H'=A'−R₁' ha rango3 e supporti O+linea in I / I+linea in O. La loro intersezione è S', somma delle due linee O,I, e l'inverso di A' si restringe a S' con diagonale zero. Contraddizione di nuovo.

### rank H=3, j=0
Ora H=β₁−R₁ è una somma saturata di rank2+rank1. Quindi i suoi supporti sono O₁+⟨l⟩, I₁+⟨r⟩ dove R₁ è l⊗r a scala. La loro intersezione ha dimensione≥2 (contiene S), dunque la somma ha dim≤4 e coincide con la stella 1 che già contiene O₁+I₁. Quindi tutti i nonordinari e R₁ su D ignorano gli archi e,f.

Prendi la slice in e=E23, e negli ultimi due argomenti sulla stella 1. Le nonordinarie muoiono; le ordinarie di 2 e 3 possono fornire soltanto b⊗a, d⊗c (forme centrali valutate in e), più eventuali matrici con riga a (e nella seconda gamba di 2, la restante forma entra sulla riga) o colonna d (e nella terza gamba di 3). L'altra ordinaria contribuisce un multiplo di R₁, e il vero termine è d⊗a. Dopo eliminare riga a e colonna d, occorre coefficiente nonzero di R₁, con l_d r_a≠0. Le entrate c⊗a e d⊗b non ammesse forzano l_c=r_b=0. Analogamente nella slice f=E32, la vera entrata è b⊗c, e dopo eliminare riga c e colonna b restano richiesti l_b r_c≠0, mentre le entrate a⊗c e b⊗d forzano l_a=r_d=0. Dunque l∈I₁, r∈O₁, e S=⟨l,r⟩. L'inverso di H=β₁−R₁ è un pairing fra due blocchi incrociati, e ha diagonale zero sulla base (l,r) di S. Contraddizione.

**Residui:** rank H=3, j=1 (senza saturazione 4); oppure rank H≤2 con m,w indipendenti. Non si affronta qui il nodo ripetuto diverso dal nodo dell'eccezione.
