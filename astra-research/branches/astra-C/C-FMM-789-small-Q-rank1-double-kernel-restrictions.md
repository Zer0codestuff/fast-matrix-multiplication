# C789 · Piccolo Q rank1: quattro rette raw determinate e vincoli sui supporti

Contesto e notazione C788; il pairing fisico identifica x_H=e₁, y_H=e₁*, x_S=e₂, y_S=e₂*. Pongo d(r)=r₁₁, φ(r)=r₁₂, ψ(r)=r₂₁ per r∈R=sl₂. Sia D_S=R+⟨x_S,y_S⟩. Le quattro P-only a,b su D_S fattorizzano rispettivamente attraverso
`A_*(z)=z_R−z_x r_v+λ z_y r_u`, `B_*(z)=z_R+λ z_x r_v−z_y r_u`. Indico K_A,K_B i loro kernel. Il quinto slot a_0=y_S*, b_0=x_S*, g_0(Q)=1. Tutto il raw Q scompare sulle tracce K_A³, K_B³, e su un H con due ingressi D_S; il raw P è spento se compare un H.

## Vincoli fisici dai due kernel
Scrivo ε_i=g_i(y_H), δ_i=g_i(x_H); α_i=a_i(x_H), β_i=b_i(y_H), α·β=1. Per z,w∈D_S, gli ordini con un H sono esattamente

```
T(y_H,z,w)=φ(z_R) w_x
           =Σ ε_i a_i(z)b_i(w)+Σ β_i g_i(z)a_i(w)+ε_0 z_y w_x.
T(x_H,z,w)=z_y ψ(w_R)
           =Σ δ_i a_i(z)b_i(w)+Σ α_i b_i(z)g_i(w)+δ_0 z_y w_x.
```

Per K_A² nella prima e K_B² nella seconda, prendi i generatori `x_S+r_v,y_S−λr_u` e `x_S−λr_v,y_S+r_u`. Segue
`φ(r_v)=ψ(r_u)=0, ε_0=−λφ(r_u), δ_0=−λψ(r_v)`. Quindi r_u è triangolare superiore, r_v triangolare inferiore.

Nell'ordine `T(y_H,z,r)=0` con z∈K_A,r∈R, l'unica relazione fra a_i|R è β, dunque g_i(z) è costante sul supporto β. Valuta `T(x_H,y_H,z)=d(z_R)=Σα_iβ_i g_i(z)`: questa costante è d(z_R). Analogamente g_i(z)=d(z_R) sul supporto α per z∈K_B da `T(x_H,r,z)=0`. In particolare, per ogni i in entrambi i supporti, λ≠−1 (C788) implica
`g_i(r_u)=d(r_u), g_i(r_v)=d(r_v), g_i(x_S)=g_i(y_S)=0`.

Poni Mε(r,s)=Σ ε_i a_i(r)b_i(s), Mδ analogo. I due ordini con z∈R,w∈K_A e quelli con z∈K_B,w∈R danno
`Mε(·,r_u)=0, (1+λ)Mε(·,r_v)=φ` e `Mδ(r_v,·)=0, (1+λ)Mδ(r_u,·)=ψ`.
Quando il valore comune ε_H di ε sul supporto β è nonzero, deve esistere uno slot j fuori da β con ε_j=0: infatti D_ε B_R r_u è nella relazione β. Se ε fosse nonzero anche fuori β, B_R r_u sarebbe proporzionale a β, e l'ortogonalità ad α (α·β=1) darebbe r_u=0. Duale per δ_H e α. Nella variante tripla+cubo C782 entrambi i valori comuni sono nonzero; quindi **α,β non sono pieni**, e ognuno ha almeno uno slot extra con centro corrispondente zero.

## I quattro generatori sui tre zeri raw
Ciascuno dei quattro generatori k di K_A,K_B soddisfa T(k,k,k)=0: il suo pezzo esterno è unilaterale e tr(k_R³)=0. Le quattro ordinarie muoiono per kernel; la quinta ha almeno una delle gambe a,b zero. Il raw Q è spento. Dunque il prodotto delle tre forme raw della singleton P deve zero su k. Le loro immagini nel piano raw (F,G), da C788 e dal Gram simmetrico, sono:

```
x_S+r_v     ↦ H⁻ᵀ e_y       y_S−λ r_u ↦ −λ H⁻ᵀ e_x
x_S−λ r_v   ↦ −λ H⁻¹ e_y     y_S+r_u   ↦ H⁻¹ e_x.
```

Sono tutte nonzero. Siano ℓ_i le tre forme centrate, ℓ₁+ℓ₂+ℓ₃=0, e H=m Σℓ_i⊗ℓ_{i+1}, m≠0. H manda le tre rette radice (coordinate raw (0,t,−t) o cicliche) nelle tre rette delle differenze ℓ_i−ℓ_{i+1}. Perciò F,G sono proporzionali a **due diverse** di tali differenze. Hᵀ dà lo stesso insieme. Nella carta ℓ₁−ℓ₂=aF, ℓ₂−ℓ₃=bG, a,b≠0 (l'altra è l'ordine opposto), inversione esatta:
`H⁻¹=[[-1/(a²m),−1/(abm)],[2/(abm),−1/(b²m)]]`.
In particolare in entrambe le carte C788 impone `2d(r_u)²=−1/(a²m),2d(r_v)²=−1/(b²m)`, quindi i due termini diagonali sono obbligatoriamente **nonzero**. Si tratta di una discreta normal form sulla singleton, non ancora un'esclusione della carta.
