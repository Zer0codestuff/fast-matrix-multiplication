# C-FMM-218 · Due orbite sostengono Q; almeno una è pura su F
 
Continuazione di C187/C217, in caratteristica zero (fino a ℂ): 7 orbite true/all-active, un cubo, una sola orbita multi-traccia; essa lavora sul proiettore P di rango2. Usa D=R⊕X⊕Y come in C217 e Q di rango1. Le sei orbite regolari hanno forme (t_i,v_i,w_i) con le due famiglie v_i,w_i indipendenti (C217).
 
## Restrizione al pencil P/Q
La slice su Q è esattamente il pairing Y×X di rango2. Nella base delle sei forme per gamba, il pencil ha coefficienti diagonali t_i(f), quindi esattamente due orbite valutano nonzero su Q. Per le due, le v_i sono forme pure su Y e le w_i forme pure su X, perché devono generare precisamente i supporti della slice Q. Un cambio di coordinate in P e riscalature consentono di scrivere queste due orbite come (t_i,y_i,x_i), i=1,2, con t_i(Q)=1. Scrivi μ_i=t_i(P). Le altre quattro hanno t_j(Q)=0 e t_j(P) nonzero. Ne segue
`M = β_P − μ₁ y₁⊗x₁ − μ₂ y₂⊗x₂ − H`
di **rango esattamente 4**, essendo la somma di quattro prodotti con entrambe le gambe indipendenti. Qui H è l'aggiornamento rank2 dell'eccezione; le sue due gambe hanno in comune il medesimo piano U=span(u,v,w) di covettori.
 
- Se μ₁ e μ₂ fossero entrambi nonzero, β_P−Σ μ_i y_i⊗x_i sarebbe nondegenere (rango7: 3+2+2). Togliendo rango2 resterebbe rango≥5, contraddizione. **Almeno un μ_i è zero.**
- Se precisamente μ₁=0 e μ₂≠0, la matrice prima di togliere H ha rango6. La caduta a 4 è saturata: sia le gambe di H sia le gambe di M sono incluse nei rispettivi supporti della matrice rank6. Dunque l'eccezione si annulla sui due vettori base puri Y₁,X₁; le quattro orbite di M hanno v_j(Y₁)=w_j(X₁)=0. Questo non basta da solo a far diventare canonica la prima orbita: in (z,Y₁,X₁) le orbite regolari possono ancora contribuire in altri due termini ciclici.
- Se μ₁=μ₂=0, l'inclusione di U in almeno uno dei due supporti di β_P è obbligata. Infatti, se d_L,d_R sono le dimensioni delle proiezioni di U fuori dai due supporti, la disuguaglianza di Sylvester applicata ai fattori di β_P−H dà rank(β_P−H)≥5−2+d_L+d_R. Come il rango è 4, d_L+d_R≤1. In particolare o U si annulla su Y, o si annulla su X (o entrambe).
 
## Esclusione se μ₁=μ₂=0 e U⊂R*
In questo caso le quattro v_j di M si annullano su Y e le quattro w_j su X. Per f∈L=P M₃ P, x∈X,y∈Y, la valutazione nel verso (f,x,y) lascia solo `Σ_j t_j(f)v_j(x)w_j(y)`: le due orbite Q sono pure Y/X sulle due gambe, l'eccezione è tutta su L, e i due versi addizionali delle quattro orbite P-only si annullano per `w_j(x)=v_j(y)=0`. La mappa L→(X⊗Y)*, f↦tr(fxy), ha rango4. Dunque le quattro θ_j=t_j|L sono indipendenti, e ogni v_j|X e w_j|Y è nonzero.
 
Da C217 il kernel sinistro r è in R+X, con β_I(r,·)=H(r,·)∈U⊂R*, quindi r∈R. Valuta ora (r,f,x) con f∈L e x∈X. Il tensore si annulla per gli indici a blocchi; si annullano anche le due orbite Q (non c’è un ingresso Y), il cubo e l'eccezione. In ogni orbita P-only si annullano il termine con w_j(x)=0 e quello con v_j(r)=0. Resta esattamente `Σ_j w_j(r) θ_j(f) v_j(x)=0`. L'indipendenza delle θ_j e v_j|X≠0 implicano w_j(r)=0 per tutte e quattro. Le w_i delle due orbite Q si annullano anch'esse su R. Quindi r sarebbe anche nel kernel destro delle sei orbite, contro la distinzione delle due rette C217.
 
Restano precisamente una μ nonzero; oppure entrambe nulle e U contenuto in esattamente uno dei due supporti (parte fuori R di dimensione1). Nessuna conclusione per altri rami.
