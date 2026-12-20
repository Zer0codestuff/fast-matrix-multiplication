# C538 · p7 F2 nonalgebra Jordan(2)+1: chiuso anche il nodo grande con una binaria

Stesse ipotesi e coordinate C535: `A=Q+N`, `N=E12`, `P=E11+E22`, `Q=E33`, `F=⟨I,A⟩`, `G=⟨P,Q,N⟩`, `D=F^⊥`, `D0=G^⊥=⟨h,N⟩⊕X⊕Y`. Qui la tripla è sul nodo grande p, il cubo sul piccolo q, la binaria sul nodo b distinto da entrambi. La gamba inattiva binaria è `w=tr(N·)` a scala, tutte le medie e il cubo annullano D0. Metti `X_i=E_{i3}`, `Y_i=E_{3i}`. Le coordinate Fourier della tripla sono u,v, con
`H=2(ω u⊗v+ω² v⊗u)` (scambia le etichette se necessario) e cubica centrata `2(u³+v³)`. Per f∈F su D0² vale `β_f=S_f+p(f)H`, con `S_f` la somma ordinaria nelle cinque stesse coppie.

## Kernel su D0 e confronto Fourier

Siano K,L gli annullatori sinistro e destro delle cinque famiglie ordinarie su D. Entrambi intersecano D0 nonbanalmente. **N non appartiene né a K né a L:** se fosse, a (N,N) sulla slice I e alla cubica N³, le ordinarie, binaria e medie si annullano, mentre le vere tracce sono zero. Si ha u(N)v(N)=u(N)³+v(N)³=0 e quindi u(N)=v(N)=0. Su F×N×D resta allora vera slice p(f)·w in una direzione, o pure la stessa a destra perché Nf=fN=p(f)N; la sola binaria ha peso b(f) e non può fornire p(f) (C535).

La slice P spenta al nodo p è f=A: su D0² β_A ha blocco Y×X identità e blocco X×Y il solo `X₂^*⊗Y₁^*`, dunque rank3. Kernel sinistro `R_A=⟨h,N,X₁⟩`, destro `C_A=⟨h,N,Y₂⟩`. Per qualsiasi r∈K∩D0⊂R_A, (r,r) su I dà `2h^*(r)^2=−2u(r)v(r)`, e sulla diagonale tripla `u(r)^3+v(r)^3=0` (la vera `tr(r³)` è zero). Se h^*(r)=0, u(r)=v(r)=0 e `β_I(r,D0)=0`, quindi r è un multiplo di N, impossibile per r≠0. Dunque K∩D0 è una retta che vede h, K ha dim2, e K non è contenuto in D0. Dualmente per L. In particolare tutte e cinque le gambe sinistre, e tutte e cinque le destre, sono indipendenti **anche ristrette a D0**: un covettore nella loro span che si annulli su D0 sarebbe multiplo di w, ma gli annullatori K,L vedono w.

Normalizza i generatori a `r=h+aN+cX₁` e `s=h+b₀N+eY₂`. I pairing veri `β_I(r,r)=β_I(s,s)=β_I(r,s)=2`, quindi valgono anche per H. Da `u(r)v(r)=u(s)v(s)=−1` e dalle cubiche svanite, scrivi `u(s)=ζu(r), v(s)=ζ⁻¹v(r)`. L'equazione H(r,s)=2 dà `ωζ⁻¹+ω²ζ=−1`, quindi ζ=1 oppure ω².

Se ζ=1, dalle due relazioni `H(r,N)=H(N,s)=0` segue u(N)=v(N)=0 (determinante nonzero dei due coefficienti). Allora `S_I(N,D0)=0`. Poiché i cinque coefficienti ordinari a I sono nonzero e le cinque destre su D0 indipendenti, N∈K, contraddizione. Resta ζ=ω². In questo caso `H(r,·)` e `H(·,s)` sono proporzionali (le due righe di coefficienti in u,v hanno rapporto 1, con gli ω orientati come sopra); su D0 sono rispettivamente `2h^*+cY₁^*` e `2h^*+eX₂^*`. Ne segue c=e=0, dunque r=h+aN, s=h+b₀N con a≠b₀. Inoltre **u(N),v(N) sono entrambi nonzero**, poiché le rispettive valutazioni su r e s differiscono. Quindi H(N,N)≠0.

## Collisione dei supporti delle cinque destre

Per la slice A pura, dall'indipendenza delle famiglie ristrette a D0 e il rango 3, esattamente **tre** ordinarie hanno coefficiente g_i(A)≠0. Le loro destre generano esattamente la riga di β_A, `⟨X₁^*,X₂^*,Y₁^*⟩`, e le loro sinistre spariscono su R_A. Quindi sull'intero spazio di righe R_A la slice `f=I−A=P−N` usa solo le altre **due** ordinarie.

Per R_A usa la base r,N,X₁. La riga r di `S_{I−A}` è zero per K. La riga N è `−H(N,·)`, e la riga X₁ è `Y₁^*−H(X₁,·)` (perché N X₁=0). Ora `H(X₁,s)=H(N,s)=0`: infatti `H(·,s)=β_I(·,s)=2h^*` su D0. Nello spazio riga di H, di dimensione 2 (o minore), l'annullatore di s ha dimensione al più 1, perché H(r,s)=2. Quindi `H(X₁,·)` è multiplo di `H(N,·)`. Che non è multiplo di Y₁^*, perché valuta nonzero su N. Ne segue che la riga di `S_{I−A}|(R_A×D0)` è precisamente il **piano** `⟨H(N,·),Y₁^*⟩`. Essendo fornita da sole due ordinarie, questo è il loro esatto span di destre su D0.

Ma i due span condividono Y₁^*, perciò la famiglia delle cinque destre ha rango ≤4 su D0 — contraddizione con il rango 5 già stabilito. Ciò chiude la tripla sul nodo grande anche sopra C.

**Conclusione:** combinato con C535, tutto il profilo Jordan(2)+1 p7 F2 nonalgebra con almeno una binaria è impossibile. Restano le due triple nonassi, oltre ai rami estranei (non è una chiusura del rango22 generale).
