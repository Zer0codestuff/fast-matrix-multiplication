# C639 · Nodo grande ripetuto eccezione/cubo: riduzioni comuni

p7 F2 split all-active, due eccezioni e un cubo, h_out=1. Una tripla singleton sta su Q rank1, l'altra eccezione (tripla oppure binaria) con il cubo sul P rank2. Il singleton è necessariamente tripla (il suo output è Q di traccia nonzero), con aggiornamento H_Q rank2 e supporto comune U_Q. In questa nota chiudo la riduzione di supporti e dimensioni, non il caso.

Siano K,L i kernel delle cinque ordinarie su D=R+X+Y. Su K, H_Q(r,·)=β_Q(r,·) appartiene a X; d_Q(r)=0 se il covettore è zero, per suriettività delle deviazioni e nondegenerazione del pairing. Dualmente su L le immagini stanno in Y.

**Sottospazi che non vedono il nodo piccolo.** Per E⊂K∩(R+X), d_Q(E)=0 e la vera cubica su E è zero. Se il nodo P ripetuto ha tripla e cubo, la relazione su due ingressi P dà `Γ Σ f_i+3δ g=0` su D, e la cubica su E dà `Γ f₁f₂f₃+δ g³=0`, Γ,δ nonzero. Nell'anello polinomiale di E, se g nonzero, tutte e tre le f_i sono multiple di g; se g=0, una f_i è zero e le altre opposte. Le quattro forme sono congiuntamente iniettive su E: se tutte si spengono, H_P(r,·)=0 e β_P(r,·)=0, impossibile per r≠0 in R+X. Dunque dim E≤1.

Se l'eccezione è binaria, normalizza f,g le due gambe attive alla medesima λ_P, e v il terzo fattore risultante. Su D il cubo ha fattore −v a scala, perché il difetto centrale dei due output si cancella; la cubica su E è `v(3fg−κ v²)=0` per κ nonzero. Se v|E nonzero, tutte tre le forme sono multiple di v per lo stesso argomento. Se v|E=0, H_P(E,·) è contenuto nella sola retta di v, dato che H_P è somma di termini f⊗v,v⊗g,v⊗v. In entrambi i casi β_P(E,·) ha rango≤1, e β_P è iniettiva a sinistra su R+X, quindi ancora dim E≤1.

Se U_Q∩X fosse zero, tutto K cadrebbe in R+X, e dim K≥2 darebbe contraddizione. Dualmente U_Q∩Y≠0, quindi U_Q è precisamente un asse in X e uno in Y. Ora β_Q(K,·) sta sull'unico asse X, e il suo kernel interno a K è K∩(R+X) di dim≤1. Dunque dim K=2 (e dualmente dim L=2), le cinque ordinarie sono indipendenti e le due rette K∩(R+X), L∩(R+Y) hanno dim1. Rimane il calcolo completo delle cinque dyadi con correzione su P.
