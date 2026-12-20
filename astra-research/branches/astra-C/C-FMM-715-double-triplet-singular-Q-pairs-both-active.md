# C715 · Ultima carta singolare: l'asse spento vede obbligatoriamente entrambi i centri Q

Contesto della carta C714. Denota `A_j(Y),B_j(X),G_j(D)` le due orbite ordinarie Q, normalizzate in modo che la slice Q sia `Σ_j A_j(y)B_j(x)=y x`. In particolare A₁,A₂ sono una base di Y*, B₁,B₂ la corrispondente base X*. Le ordinarie P usano a,b,g come in C708, con `b₁|V=β`, `b₂|V=cβ`, `γ=g₁(x₀)=g₂(x₀)≠0`, `a₁+c a₂=(h/γ)β`, `g₁−g₂=−(h/α₁)β` su V e a₃(x₀)=b₃(x₀)=g₃(x₀)=0. C714 dice β|X≠0, β(x₀)=0.

La slice P dà `b₂(y)−c b₁(y)=−(c/α₁) y x₀`, perché α₂=−α₁/c e H_P(x₀,·)=0. Calcola prima `T(x₀,z,y)=0` per z∈V e y∈Y. Le triple raw muoiono, e la terza ordinaria P muore in tutti gli ordini. Dalle prime due ordinarie e dalle Q resta

```
0 = β(z) J(y) + (γ/α₂)a₂(z) y x₀
    + Σ_j A_j(y) B_j(x₀) G_j(z),
J(y)=α₁(g₁−g₂)(y)+h b₁(y).
```

Scrivi J(y)=Σ J_j A_j(y). Per ogni j con B_j(x₀)≠0, segue
`G_j|V=−(γ/α₂) a₂|V−(J_j/B_j(x₀)) β`, particolarmente `G_j(x₀)=−γ`. Se invece B_j(x₀)=0, segue J_j=0.

Nell'ordine opposto, `T(z,x₀,y)=y r(z) x₀`, con r(z) la componente R. Per le ordinarie P si ha come in C710 `g₂(z) yx₀ + β(z) F(y)`, dove `F(y)=γ(a₁+c a₂)(y)−h b₁(y)` è indipendente da yx₀. Le Q aggiungono soltanto `Σ_j G_j(x₀)A_j(y)B_j(z_X)`.

Se l'asse x₀ vede **un solo** B_j, quel A_j è proporzionale a yx₀ dalla slice Q. L'altro Q, con B_j(x₀)=0, contribuisce comunque tramite il suo centro G_j(x₀) nell'ordine opposto. Dicotomia esatta:

- Se entrambi B_j(x₀) nonzero, allora G₁(x₀)=G₂(x₀)=−γ, e `G₁|V−G₂|V ∥β`. In particolare sono uguali su R Borel, e dall'ordine opposto si ha per ogni x∈X, `g₂(x) yx₀ + β(x)F(y)=γ y x`.
- Se solo B₁(x₀) nonzero, allora J∥yx₀ e `G₁|V=−(γ/α₂)a₂|V−ρβ`. Proiettando l'ordine opposto modulo yx₀ sugli x∈X, `0=β(x)\bar F+G₂(x₀) B₂(x)\bar A₂`. Poiché β|X≠0 e β(x₀)=B₂(x₀)=0, questo forza **G₂(x₀)≠0**, con valore esatto determinato da β|X, F e A₂. Questo secondo caso quindi rimane: anche un'orbita Q con B₂(x₀)=0 ha però centro G₂(x₀) attivo.

Dunque x₀ è visto da entrambi i centri Q in qualunque dei due casi. Non si può escludere B₂(x₀)=0 con questa identità, perché il suo centro rimane nonzero.
