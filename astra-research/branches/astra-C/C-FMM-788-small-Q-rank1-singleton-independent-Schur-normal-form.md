# C788 · Q rank1 con singleton P a due assi: forma di Schur esatta e due covarianti obbligatorie

Contesto residuo C783, Q piccolo ripetuto binaria/tripla+cubo, H_Q rank1, singleton P con `U_P∩R*=0`. Tutte le cinque ordinarie sono P-attive; l'unico Q-active è pura reverse sul paio fisico S della singleton, `S_Q=y_S*⊗x_S*` a normalizzazione. Il suo coefficiente su P è **λ≠0**. Il paio Q raw è H, corrispondente e opposto S. Dopo togliere il contributo λ S_Q, restano quattro P-only e una slice S'_P rank4. Il blocco R×R `S_R=β_R−H_P(R,R)` è invertibile, come C782 (quattro supporti, circuiti α,β con α·β=1 dal blocco P sugli assi H).

Scegli forme raw normalizzate del piano U_P `F=x_S*+u`, `G=y_S*+v`, u,v∈R*, e chiama H la matrice 2×2 del pairing eccezionale in queste coordinate. Identifica r_u,r_v∈R coi loro duali di traccia. Poiché S'_P ha rank4 e il suo Schur esterno al blocco interno R ha già una dyade pura sull'asse H (coefficienti originari di β_P), il resto del complemento di Schur sul paio S è **zero**. Se `C = [u;v]` sono le due righe su R, il correttivo effettivo è

```
Ĥ=H+H C S_R⁻¹ Cᵗ H = (H⁻¹−C β_R⁻¹ Cᵗ)⁻¹ = [[0,1],[−λ,0]] .
```

La prima uguaglianza segue da eliminazione, la seconda dal lemma Woodbury (entrambi invertibili), la terza dalla slice positiva su X_S×Y_S e dalla pura reverse tolta. Pertanto il Gram fisico delle due forme interne è determinato:

```
C β_R⁻¹ Cᵗ = H⁻¹ − [[0,−1/λ],[1,0]],
(H⁻¹)₁₂−(H⁻¹)₂₁ = −1/λ−1.
```

Questo determina λ dal pairing singleton. Inoltre i **lifts delle gambe P-only** su S sono esatti. Poiché le a|R e le b|R delle quattro P-only hanno rango3, e le loro condizioni di riga/colonna a x_H,y_H sono ortogonali, per ciascuna e nel paio S scrivi `a_i(e)=a_i(r_A(e))`, `b_i(e)=b_i(r_B(e))` con r_A,r_B∈R. Dalle slice miste o da Woodbury:

```
r_A(x_S)=−r_v,  r_B(x_S)=λ r_v,
r_A(y_S)=λ r_u, r_B(y_S)=−r_u.
```

Per esempio la riga S'_P(x_S,R)=−e₁ᵗ H C; sostituendola rispetto alla base S_R si ottiene `r_A(x_S)=−β_R⁻¹ Cᵗ Ĥᵗe₁=−r_v`.

Da questi lifts seguono due identità generali utili. Poni δ_i=g_i(x_H), ε_i=g_i(y_H). Dalle due tracce nulle `T(r,r_v,y_H)=0` e `T(r_u,r,x_H)=0` (le raw P vedono zero sull'asse H, le raw Q zero su R), sottratte alle corrispondenti mixed fisiche, si ricava

```
y_H r x_S = (1+λ) Σ_i ε_i a_i(r)b_i(r_v),
y_S r x_H = (1+λ) Σ_i δ_i a_i(r_u)b_i(r).
```

I termini Q-active svaniscono perché puramente reverse e le a,b annullano R. Quindi λ≠−1, entrambe r_u,r_v nonzero, e i due nilpotenti duali offdiagonali sono vincolati dai centri di C782. Questo è un modello esatto della carta, non un'esclusione; la restante difficoltà è imporre l'intera cubica/sl₂ alle quattro P-only. Il pilot C780/C781 non ha trovato alcuna soluzione, dato numerico non conclusivo.
