# C406 · Chiusura del ramo con condivisione S₂/β₃ nel residuo binario p6+4

C398 ha lasciato soltanto il riuso misto sulla slice 1. Conserva a,b,c,d,e,f=12,21,13,31,23,32. Il residuo di S₂ dopo la coppia condivisa f⊗e è (b⊗a-kappa' L⊗L), con (kappa'
e0) e (L) proporzionale a (alpha e-\beta f); qui (z=alpha e+\beta f), αβ≠0 e (2κalpha\beta=1). Normalizza la coppia riusata su 1 come (l=l_b b+L, r=r_a a+L, q=gamma l⊗r), e (w=l_b b+r_a a+L) a scala, con (gamma l_b r_a=1) (C398). L'altra coppia noncondivisa di β₃ è d⊗c.

## La quinta coppia modulo w
La decomposizione (A=\beta_1-q=H_1+R_1) è saturata 3=2+1; in basi (a,c,l) e (b,d,r), A è diagonale (1,1,−γ). Scrivi (R_1=p⊗q'). Il pairing inverso di A rende ortogonali i blocchi di H₁ e R₁ (incrociando i supporti riga e colonna). Poiché w sta nei due supporti di H₁, (A^{-1}(w,p)=A^{-1}(q',w)=0). Siccome w ha colonne (l_b b+r) e righe (r_a a+l), ciò impone (p_l=gamma l_b p_a=p_a/r_a) e (q'_r=gamma r_a q'_b=q'_b/l_b). Quindi
`p∈span(c,w),qquad q'∈span(d,w).`
Non serve conoscere le componenti di p,q' su w.

## Una sola slice fuori da uno span 3D
Sia (N_0=langle E12,E21,E23,E32anglecapker wcapker z) come spazio di matrici. Ha dimensione2, e le restrizioni di a,b sono una base delle coordinate (le due condizioni indipendenti risolvono e,f); ponendo (ell=r_a a+l_b b), su (N_0) si ha (L=-ell) ed e,f sono multipli nonzero di ℓ.

Prendi la prima gamba E13 e gli altri due argomenti in (N_0).
- Tutti i nonordinari muoiono: le cubiche dei nodi su D e l'eccezione hanno ogni termine con un fattore w o z, che valgono zero su tutti e tre gli argomenti.
- La quinta coppia (p⊗q') e l'altra di β₃ (d⊗c) sono entrambe nulle in ciascuna gamba traceless su (N_0). Con due argomenti in (N_0), muoiono tutte le loro rotazioni.
- Le altre tre ordinarie hanno entrambe le gambe traceless sostenute in a,b,e,f, quindi si usa soltanto la loro forma centrale in E13, moltiplicata dalla coppia ristretta a (N_0). La condivisa f⊗e è un multiplo di (ell⊗ell). La coppia l⊗r diventa un multiplo di (a⊗b). L'ultima coppia di S₂ è il residuo di (b⊗a-kappa'L²) dopo aver sottratto un multiplo di l⊗r, perciò sta anch'essa nello span (langle a⊗b,b⊗a,ell⊗ellangle) dopo la restrizione.

La vera slice è (32⊗21|_{N_0}=f⊗b), un multiplo **nonzero** di (ell⊗b). Nel suddetto span, le componenti diagonali a⊗a e b⊗b sono entrambe prodotte unicamente da ℓ², e il rapporto dei loro coefficienti è (r_a²:l_b²) con entrambe nonzero. Invece ℓ⊗b ha coefficiente a⊗a zero e b⊗b nonzero. Contraddizione.

Combina con C398: nessuna condivisione S₂/β₃ è possibile nel caso z fuori da O₂,I₂. Restano il caso 3+2 disgiunto e z∈O₂ oppure I₂. Non è concluso rank22 generale.
