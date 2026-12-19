# C-FMM-220 · Discretizzazione del caso μ₁=μ₂=0 con deviazioni da un solo lato
 
Nelle ipotesi C217/C218, siano entrambe le orbite attive su Q pure su Q in F, e U contenuto in un solo supporto della slice P. Inversione e trasposizione scambiano i due casi; supponi U⊂R*+X*, non contenuto in R*. Il vettore r del kernel sinistro di C217 è allora in R: già r∈R+X, e β_I(r,·)=H(r,·)∈R*+X*, per cui la sua componente X (che aderirebbe a Y*) è zero.
 
Ruota le deviazioni affinché u(r)=0, v(r)=h, w(r)=−h con h≠0. Dalla formula `β_R(r,·)=γh(w−u)` e l'annullamento su X segue `u|X=w|X=ℓ≠0, v|X=−2ℓ`. Indica con g=⟨u_R,u_R⟩ la forma traccia inversa sul blocco R, non su D. Valutando u_R e v_R sulla forma di r si trova
`⟨u_R,v_R⟩=−2g`, `⟨v_R,v_R⟩=4g−1/γ`.
 
Sia M=β_P−H il pencil residuo delle quattro orbite P-only, rango 4. Il suo kernel destro ha dimensione3; interseca X esattamente nella retta X₁=ker ℓ, perché l'aggiornamento H ha entrambe le gambe spanning U e β_P(·,X)=0. Prendi un complemento K a X₁ nel kernel, scelto in R⊕span(X₂)⊕Y con ℓ(X₂)=1. Per z∈K, le due coordinate (a,b)=(u(z),v(z)) sono indipendenti: se entrambe nulle, H(·,z)=0 e M(·,z)=0 danno z∈X e quindi z∈X₁. Poni c=−a−b=w(z). L'identità β_P(·,z)=H(·,z) determina precisamente:
 
- la componente Y(z) è `−3γ c Y₂`, con Y₂ duale a ℓ (cioè Y₂(X₂)=1 e Y₂(X₁)=0);
- il blocco R(z) è la traccia inversa di `γ[(b−a)u_R+(−2a−b)v_R]`;
- da cui ℓ(X(z)) = `a + 3γ g c`.
 
Su tre ingressi z∈K si annullano le quattro orbite P-only (kernel destro), e il cubo. L'uscita target e le due orbite Q sono ciascuna un prodotto di x=ℓ(X(z)), y=−3γc e una forma lineare: la traccia cubica è 3xy R₂₂(z) e l'uscita Q è `3xy·Σ_i t_i(z)y_i(Y₂)x_i(X₂)`. Rimane il prodotto eccezionale 3γabc, con tre fattori distinti. Quindi x è una delle tre direzioni a,b,c; non può essere c perché y è già c. Si ottiene la dicotomia esatta:
 
- **g=0**, x=a e il kernel destro comune s annulla u; sui reali u_R=0 perché ortogonale al timelike r, e il blocco R(s) è proporzionale a r;
- **g=1/(3γ)**, x=−b e s annulla v.
 
Inoltre, sui reali la retta X₁ non può coincidere con uno dei due assi X canonici delle orbite Q. Se lo fosse, nella valutazione cubica su z+s₀X₁ (z∈K), le due orbite Q non cambierebbero al primo ordine in s₀: i loro prodotti x_i·y_i hanno solo l'indice complementare, e il termine t_i(X₁)x(z)y(z) si annulla a z=s perché x(s)=0. Anche l'eccezione non cambia, e il coefficiente lineare di tr((s+s₀X₁)³) impone R₂₁(s)=0 poiché y(s)≠0. Ciò darebbe tr(R(s)²)≥0, vietato da C217. Per la scelta del complemento K, s è in K perché s∈R+Y e non ha alcuna coordinata X. Dunque nel caso reale ancora aperto X₁ deve essere una combinazione dei due assi Q; nell'orientamento trasposto vale la condizione duale.
 
I due valori di g valgono già in caratteristica zero complessa. L'esclusione dell'allineamento e u_R=0 nel ramo g=0 usano il segno reale. Non vi è ancora esclusione dei due rami misti.
