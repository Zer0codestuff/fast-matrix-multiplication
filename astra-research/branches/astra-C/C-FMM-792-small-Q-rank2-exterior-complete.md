# C792 · Completo il piccolo Q con raw puro esterno nel residuo p7 F2 split h_out=1

Con C765,C787,C790,C791, rimaneva il rank H_Q2, rank S_Q1, binaria. Uso la normal form esatta C791. Questa nota lo esclude con due pivot fisici, lo stesso blocco a una rotazione e un singolo residuo Schur nonzero. Restano le sole carte raw Q con covariante interna, non rank22 globale.

## Eliminazione di un parametro

Pongo `h=E₁₃,k=E₃₁,x=E₂₃,y=E₃₂` e `v=k*, f=τ y*−(η+1)k*, g=h*+η k*, η²+η+1/3=0`. La quinta ordinaria ha a₀=y*, b₀=x*−τ k*. Per le quattro P-only `a_i(y)=λ a_i(r_u)+λτ a_i(h)`, `r_u=dD+u_bE₁₂, r_v=d_vD+v_cE₂₁` e `Σ a_i(h)b_i(k)=1`. Con β_i=b_i(k), ε_i=g_i(k), l'ordine T(k,k,r)=0 su R implica che ε_i è costante sul supporto β (unica relazione fra a_i|R). L'ordine T(k,k,h)=0 impone valore η+1, perché il raw binario Q dà −(η+1). Infine T(k,k,y)=0 dà rispettivamente τ η dal raw Q, λτ u_b dalla quinta ordinaria e λτ(η+1) dalle P-only. Dunque
`u_b=−1−(1+1/λ)η`.
Questo è nonzero: se fosse zero, dal Gram C790 il prodotto u_b v_c potrebbe essere zero solo a λ=1/2 o 2, che richiederebbero η=−1/3 o −2/3 (non radici). Restano esattamente i quattro orientamenti/segni di C790, senza altre biforcazioni.

## Restrizione e tre eliminazioni

Sottrai alla traccia il singleton P, il raw binario Q e la quinta ordinaria. Prendi a sinistra `(x−λr_v,y+r_u,h)`, a destra `(x+r_v,y−λr_u−λτh,k)`, e al centro in ordine `(P,x,y,h,k,D,E₁₂,E₂₁)`. Sopravvive una sola rotazione per le quattro P-only, quindi la matrice di flattening ha rango ≤4. Le righe 3 e 5 (0-based, lessicografico) sono le sole che possono contenere il valore incognito g₀(t) attraverso il prodotto a₀(z)b₀(w); i coefficienti residuali sono −1 e τ. Sostituisci riga 5 con riga 5+τ riga 3, poi togli riga 3. Le righe qui successive sono indicizzate nella matrice con ordine originale 0,1,2,4,5,6,7,8.

Nella matrice risultante, le righe (2,6,7) sulle colonne (E₁₂,E₂₁,P) formano l'identità. La colonna h ha un solo pivot, alla riga 4, uguale a `−τ(η+c)(λ+1)/(ηλ+η+λ)`, con c=1,1/3,0,2/3 in ordine (rot,sign)=(0,+),(0,−),(1,+),(1,−). È nonzero: η non è razionale, e il denominatore è −λ u_b. Abbiamo già quattro pivot indipendenti. Gli altri scarti di riga devono dunque tutti annullarsi dopo eliminazione con tali pivot. Per i casi (0,−),(1,+),(1,−), lo scarto della riga 0 in colonna x è rispettivamente `(2/81,1/27,1/81)*(λ+1)^3/(d² λ)`; nel caso (0,+), lo scarto a riga 1 in colonna D è −2(λ+1). Sempre nonzero; il rango è almeno 5, contraddizione.

I valori sono verificati simbolicamente in `fmm_small_q_rank2_exterior_certificate.py`, argomenti (0,1),(0,−1),(1,1),(1,−1); output `C-FMM-792-proof.log`. Si usa solo sostituzione esatta di matrici 3×3, quattro pivot e un elemento Schur per carta, nessuna assunzione numerica o Gröbner.
