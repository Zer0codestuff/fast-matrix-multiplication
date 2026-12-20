# C782 · Piccolo Q con H_Q di rango1: coordinate raw complete sulle due ali corrispondenti

Profilo C644, ripetizione eccezione+cubo sul piccolo Q. Sia H_Q rank1. Dalle due covarianti pure `H_Q(y₀,·)=β_Q(y₀,·)`, `H_Q(·,x₀)=β_Q(·,x₀)` segue H_Q = prodotto nonzero tra una forma pura Y e una pura X, con `y₀x₀≠0` e il blocco reverse coincidente con β_Q sulla coppia corrispondente x_H=x₀,y_H=y₀. S_Q è rank1 e l'unica Q-active è puro reverse sul paio opposto X_S,Y_S. La singleton P raw annulla tutto x_H,y_H. Nel caso tripla+cubo, W_Q=2 (il raw3 avrebbe H_Q nondegenere, per media+Fourier), il suo supporto è precisamente le due forme di H_Q (indipendenti). Nel caso binario rank1, una delle due gambe f,g è multipla del fattore inattivo v; v deve essere puro asse e le altre forme sono nel medesimo piano esterno, via bilancio cubo. Dunque in entrambi i raw del Q si annullano su R e vivono su x_H,y_H.

## Binaria

A dualità, normalizza v=x sulla coppia, `f=y−(γ+1)x`, `g=γ x` e il cubo `(Q−x)^3` di peso1. H_Q è y⊗x. La cubica raw su D ristretta alla coppia è `3γ yx²−[3γ(γ+1)+1]x³`. In x_H³ le ordinarie muoiono perché tutte le b_i(x_H)=0, e in y_H³ muoiono perché tutte le a_i(y_H)=0; il singleton P è spento. Dunque `γ²+γ+1/3=0`, in particolare γ≠0. Resta esattamente il mixed **3γ x²y**, nulle le altre forme cubiche.

## Tripla+cubo

In coordinate raw Fourier u,v e media m=A u+B v, pesi Γ,δ con Γ+δ=1, pongo C=1+Γ/δ=1/δ. Il pairing `H_Q/Γ = ω u⊗v+ω² v⊗u+C m²` deve avere rango1. Le Fourier sono indipendenti (lo skew è nonzero), dunque `C A B=1`. Le direzioni raw x_H e y_H, rispettivamente radicale sinistro e destro, hanno coordinate `u=1,v=(A/B)ω²` e `u=1,v=(A/B)ω`. Su ciascuna la cubica raw deve zero per l'argomento sopra. Si ottiene `A⁻³+B⁻³+C(C+1)=0`, con prodotto `A⁻³B⁻³=C³`, cioè `{A⁻³,B⁻³}={−C,−C²}`. C≠0,1. In coordinate fisiche proporzionali X,Y alle due rette radicali, dopo dividere Γ:

```
F_raw= (X+Y)³ + C³ A⁶(ω² X+ω Y)³
       + 3 C A³(ω X+ω² Y)(X+Y)(ω² X+ω Y)
       − [1−(C−1)²] A³(ω X+ω² Y)³.
```

Il prodotto misto dei tre fattori tra parentesi è `X³+Y³`, quindi non dà misti. Per A³=−1/C i coefficienti X²Y e XY² (divisi 3) sono nonzero, a segni opposti, proporzionali a `(C−1)(ω−ω²)`; per A³=−1/C² sono nonzero, proporzionali a `(1−1/C)(1−ω)` e al corrispondente 1−ω². Quindi **entrambi** i monomi misti sono nonzero per la variante tripla, in contrasto con la binaria.

## Condizione sui supporti ordinari se U_P∩R*=0

Le quattro P-only a|R,b|R hanno rango3. Poni α_i=a_i(x_H), β_i=b_i(y_H) normalizzando g_i(P)=1; α·β=1. K/H e i misti di S_P danno `ker(B_R^T)=Cα`, `ker(A_R)=Cβ`, e `S_P(R,R)=A_R B_R` invertibile perché α·β≠0. Scrivi δ_i=g_i(x_H), ε_i=g_i(y_H). Dagli ordini con due x_H o due y_H e un ingresso R, δ è costante sul supporto α e ε su quello β, coi valori determinati dai due misti raw Q. Nella binaria orientata sopra, il valore ε è zero. **Se β avesse tutti quattro componenti nonzero, ε sarebbe tutto zero**. Allora `T(r,s,y_H)=0` darebbe (per r,s interni) che `β_i g_i|R` stanno nella unica relazione di `a_i|R`, cioè tutti i g_i|R coincidono. In `T(r,x_S,y_H)`, il vero valore è nonzero per qualche r, ma le P-only darebbero quella forma comune moltiplicata per `S_P(x_S,y_H)=0`; gli altri termini muoiono perché ε=0/a_i(y_H)=0, Q-only reverse e raw assenti. Assurdo: **la binaria richiede β con zero**, e la variante duale analogamente α con zero. Non chiude ancora i supporti più corti o U_P con una retta interna.
