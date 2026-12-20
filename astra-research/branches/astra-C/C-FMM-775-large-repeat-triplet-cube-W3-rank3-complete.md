# C775 · Grande P tripla+cubo W_P3: rank S_P3 finalmente escluso

Completa il ramo C774. Con rankS_P=3 e W_P3, le raw ext hanno ranghi (1,0) o duale (la carta interamente interna C646 è chiusa). Assumi Y raw spenta. Allora `K⊂R`, K e L condividono esattamente una retta n (i piani covarianti 2D in W_P3 si intersecano; la skew raw ha radicale 1D), quindi Γ=δ=1 e n semisemplice normalizzato e `S_n−S_P=β_{n−P}` puro (C769/C774). Su D_s=R'⊕X⊕Y la slice pura rank2 è `−2(e₂₁*⊗e₁₂*+x₋*⊗y₋*)`; R' sono le due unità fuori diagonali. K deve annullarla a sinistra, quindi `K=Cn+Ce₁₂`; pongo k=E₁₂. Non affermo che k∈L.

## Normalizzazione raw sul piano fuori diagonale/esterno

Su D_s il raw P è interamente Fourier u,v e il cubico è `u³+v³`; il pairing raw è `H_P=ω u⊗v+ω² v⊗u` a scambio dei due Fourier. Da `H_P(k,·)=β_P(k,·)=e₂₁*` nonzero e `H_P(k,k)=0`, k vede un solo Fourier. Chiamalo u (se è l'altro, scambiare ω↔ω² in tutto). Allora `ω u(k) v=e₂₁*` è puramente interno, e `H_P(·,k)=ω·e₂₁*`. Il rango raw X è 1 con `v|X=0`, quindi u|X≠0.

L'ordinaria S_P ha colonna in k `S_P(·,k)=(1−ω)e₂₁*` e la differenza pura `S_n−S_P` ha colonna in k `−2e₂₁*`. Indipendenza delle cinque sinistre implica che per ogni slot con b_i(k)≠0, necessariamente P-attivo (gli altri sono Q-only puri esterni), normalizzato `g_i(P)=1`, vale

`g_i(n)−1 = −2/(1−ω)`.

Tutti tali indici sono dunque fra i **due** slot della slice pura rank2; inoltre nessuno è Q-active perché tutte le b_Q sono esterne. Ciascuna delle loro sinistre appartiene a span(e₂₁*,x₋*) e la destra a span(e₁₂*,y₋*) dalla slice pura.

## Perché entrambi gli slot sono indispensabili e ciò contraddice la slice esterna

Per `(k,k,x)`, x∈X, la vera traccia è zero (k²=0). Raw Q muore su k, raw P dà `u(k)²u(x)` nonzero come forma su X; fra le ordinarie rimane `Σ a_i(x)b_i(k)g_i(k)` dato che k∈K uccide tutte le a_i(k). Se un solo b_i(k) fosse nonzero, da `S_P(·,k)∝e₂₁*` quel suo a_i sarebbe puramente interno e non potrebbe compensare la cubica raw su X. Perciò sono **entrambi** i due slot della slice pura, e l'ordinario in `(k,k,x)` dimostra anche `u|X∥x₋*` (le due a rimangono in span(e₂₁*,x₋*)).

Su X×Y, il pairing S_P è la piena identità fisica: H_P muore sulla Y. I due slot della slice pura danno solo il verso `x₋⊗y₋`, perché i rispettivi supporti sono quelli sopra. **Il terzo P-active** dà una dyade, quindi necessariamente copre `x₊⊗y₊` e **il coefficiente complessivo dei due slot puri su `x₋⊗y₋` è 1**: altrimenti il rimanente, diagonale con coefficiente + pari a 1, sarebbe rank2 e non una dyade. Ora la stessa somma dei due P-active, con *uguale* moltiplicatore `g_i(n)−1`, rende la slice pura `β_{n−P}` completa. Il suo coefficiente su `x₋⊗y₋` è −2, quindi `g_i(n)−1=−2`. Contraddizione con `−2/(1−ω)`.

Questo esclude tutti i casi rankS_P=3, incluso se il singleton Q avesse rango ordinario2 o3 (non abbiamo scelto il conteggio). Insieme a C773 rimane **solo** rankS_P4, (x,y)=(1,1), `W_P∩R*=1`, rankS_Q2 e Γ=δ=1. Nessuna conclusione per rank22 globale.
