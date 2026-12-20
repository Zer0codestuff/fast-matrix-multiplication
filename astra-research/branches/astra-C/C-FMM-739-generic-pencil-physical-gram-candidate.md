# C739 · Identità fisiche del pencil Type II e una grande famiglia esattamente esclusa

Contesto della carta aperta C734 (Type II raw3 skew). In coordinate raw X=β,Y∥w,Z∥g₂₀, scrivi `F_raw=K XYZ`, `d=H_XY−H_YX≠0`, `τ=alternante_raw(e_X,e_Y,e_Z)`. Assorbi k b₃ in una coordinata T nonraw. Dalla C733, la slice fisica è `G=H+d Y⊗X+T⊗X+X⊗T`, e il coefficiente vero g₂₀ è `C Z` con `C=−K/(3d)` (cubica della somma ciclica). La retta fisica radicale di G nell'asse Y+T è `e_Y−H_XY e_T`. L'alternante fisico è `X∧Z∧[(Cd−τ)Y+2CT]`; deve annullare tale retta. Inoltre il Gram ristretto a e_X,e_Z,e_T ha determinante `−H_ZZ`, e l'alternante ha valore 2C su tale base. L'identità sl₂ `alternante²=−2 det Gram` dà le due condizioni necessarie

```
3 d τ = K(H_XY+H_YX),    2 K² = 9 d² H_ZZ.
```

Il pilot C737 su piccoli primi verifica che, tra molte sopravvivenze formali degli altri momenti, nessuna passa i due vincoli (non è una prova su C). A rapporto di orientamento opposto, le prove razionali C738 in 12 punti (p,q) non degeneri restituiscono sempre un’unica soluzione per il solo bilancio+momenti+cubica. Interpolazione e conferma simbolica danno la famiglia

```
s=(1, (q+2p)/(p(2q+1)), (q+2p)/(q(p+2))),
λ=−(p+2)(2p+q)(2q+1)/[(p+2q)(2p+1)(q+2)],
T_i=t_i/λ ricostruite linearmente dal bilancio pesato.
```

`fmm_double_triplet_pencil_candidate_physical.py` espande simbolicamente tutti i momenti e la cubica, e verifica che su *questa famiglia* la condizione del Gram non può valere. In scala normalizzata `H=(Γ_f/3) h`, `K=Γ_f K₀`, la quantità necessaria `(1+λ)K₀²−λ d₀² h_ZZ/3` si fattorizza come

```
−8 (p−1)^3 (p−q)^3 (2p+q)^4 (q−1)^3 /
 [p² q⁴ (p+2)² (p+2q)(2p+1)(q+2)(2q+1)²].
```

I fattori del numeratore sono tutti nonzero nel dominio della famiglia: p−1,p−q,q−1 perché il raw F nonzero, e 2p+q perché s₂,s₃ nonzero. Quindi **la famiglia razionale interpolata è esattamente esclusa**, non solo un pilot. Non si può ancora chiamare escluso l'intero pencil: bisogna dimostrare l'unicità della famiglia generica e gestire le carte degeneri (oltre all'orientamento uguale e ai coefficienti raw zero). C738 macchina simbolica in corso; l'unicità in 12 specializzazioni non è un certificate globale.
