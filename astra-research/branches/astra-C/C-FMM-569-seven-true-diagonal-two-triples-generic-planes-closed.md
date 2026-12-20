# C569 · Diagonale F2 con due triple: chiuso il profilo dei kernel piani a coniugazione semplice

Ultimo caso nonalgebra p7 F2 e2+cubo dopo C568. Qui A è diagonale con tre autovalori distinti, e entrambe eccezioni triple (C501). Sia D0 l'offdiagonale 6D, G=C[A] tutta la diagonale, D=F^⊥. Medie dei nodi e cubo stanno in G (Lagrange C326) e annullano D0. Le due slice isolanti f_i sono in F e spengono l'altra tripla. **Ipotesi di questa chiusura:** f_i entrambe invertibili; le intersezioni K0,L0 con D0 dei kernel comuni delle gambe ordinarie hanno entrambe dim2; i sei autovalori della coniugazione di B=f₂⁻¹f₁ su D0 sono tutti distinti. Si può rilassare l'ultima ipotesi se si sa già K0=L0 essere un piano reciproco coordinato.

## Un piano reciproco obbligato

Su D0² vale `β_{f_i}=S_{f_i}+λ_i(f_i)H_i`, `H_i=Γ_i(ωu_i⊗v_i+ω²v_i⊗u_i)`. Poiché β_{f_i} è invertibile, le valutazioni Fourier sui due piani K0,L0 sono isomorfismi nelle due coordinate. I supporti comuni centrati sono quindi `f_i K0=L0 f_i` usando traccia, da cui invarianza di K0 per coniugazione di B. Con spettro semplice, K0 è generato da due unità radice distinte. La forma β_{f_i}|K0² è nondegenere (il Fourier è invertibile su K0), quindi le due unità sono necessariamente reciproche: `K0=L0=⟨E_ab,E_ba⟩`. Entrambi i piani centrati sono sostenuti sullo stesso blocco di due archi reciproci. Siano P il proiettore sulle due coordinate a,b, Q il proiettore sulla terza. Poni `E=X⊕Y`, `X=PMQ`, `Y=QMP`, dim4.

Su E² le slice per I,A sono quindi esatte con le stesse cinque coppie ordinarie. Anche le slice per `r=E_ab` e `s=E_ba` lo sono: ciascuna centrata su D0 si annulla con argomenti esterni, e l'ordinaria su r o s può usare solo la gamba centrale perché le altre due lo annullano per K0=L0. Normalizza con la slice β_I su E (invertibile) e scegli il lato in modo che siano precisamente
`I₄`, `D=diag(a,b,c,c)`, `R=(E12 su X)⊕0_Y`, `S=(E21 su X)⊕0_Y`,
con a≠b. Quattro matrici esatte nelle medesime cinque coppie (eventuali coppie nulle si possono contare comunque).

## Lemma 5→4, blocco con due matrici elementari reciproche

Se queste quattro matrici avessero una decomposizione nelle medesime cinque coppie, dopo invertire i coefficienti attivi g_j(I) si scriverebbero `T_f=P₀ D_f Q₀`, `P₀Q₀=I₄` con D_f diagonale (dimensione5), D_I=I₅. Completa con `Q₀P₀=I₅-u v^T`, `v^T u=1`. Allora `[T_f,T_g]= a_g b_f−a_f b_g`, con `a_f=P₀D_f u`, `b_f=v^TD_f Q₀`.

Il commutatore [R,S] ha rango2, immagine esatta X e supporto destro esatto X*. Ne segue `a_R,a_S` base di X e `b_R,b_S` base di X*. Poiché [D,R] è sostenuto soltanto in X×X, proiettare a sinistra e a destra su Y impone anche `a_D∈X`, `b_D∈X*` (b_R e a_R sono nonzero). Per I entrambi sono zero. Sia χ(f) il carattere scalare di T_f su Y. Per ogni y∈Y,
`D_f Q₀ y = Q₀ T_f y + u b_f(y) = χ(f) Q₀ y`.
Dunque Q₀(Y) sta nello spazio dei posti diagonali che hanno tutti carattere χ. Ci sono almeno due tali posti. Se sono esattamente due, il loro spazio coincide con Q₀(Y); P₀ li manda in Y, quindi la compressione su X delle quattro matrici usa soltanto gli altri tre posti. Se sono almeno tre, la compressione su X usa al più tre direzioni lineari: una comune dei posti χ e al più due altre. In entrambi i casi lo spazio delle quattro matrici ristrette a X avrebbe dimensione ≤3. Ma su X troviamo `I₂,diag(a,b),E12,E21`, indipendenti. Contraddizione.

**Conclusione:** escluso il caso sopra con kernel piani e coniugazione semplice (o piano reciproco già noto), anche su C e senza una disuguaglianza sui pesi centrali. Restano kernel con almeno una dimensione 1, coniugazioni a autovalori collidenti (piani misti), e le slice isolanti non invertibili. Nessun lower bound globale su rank22.
