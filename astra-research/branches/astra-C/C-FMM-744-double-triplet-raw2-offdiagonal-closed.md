# C744 · Chiusura completa dell’ala singolare raw 2D nel doppio P

Contesto p7 F2 split all-active, doppia tripla sul grande P e cubo puro Q. Considero x₀ raw spento, rank raw(X)=1. Se im raw(V) è 2D, C729 riduce all’unica carta α=(1,1,0) con

```
u=a₁−a₂, v=a₃ puramente interni;
b₁=qv, b₂=−qv, b₃=qu su V, q≠0;
g₁+g₃=k a₂, g₂+g₃=k a₁ su V.
```

Il supporto della slice ordinaria S(V,V)=q(u⊗v+v⊗u) ha dimensione2. In questa carta γ₁=γ₂=0 e γ₃=k≠0 per (★) C695 (o UFD e irriducibilità fisica; se k=0, le g₁,g₂ coincidono e il blocco fisserebbe x₀). Prendi x₁≠0 nella retta X∩K=ker(a₁|X), indipendente da x₀, con raw nonzero. Su x₁ muoiono tutte a e b di P; g₁(x₁)=g₂(x₁)=−g₃(x₁). La slice su x₀ è `b₁(y)+b₂(y)=y x₀`; qui b_i su Y sono le forme complete, non le restrizioni opposte su V.

## Il blocco Q non può spostare il supporto di yx₀

Scrivo A_j∈Y*, B_j∈X*, G_j le due ordinarie Q come in C715, con `Σ A_j(y)B_j(x)=yx`. Divido gli indici in J₊={j:B_j(x₀)≠0} e J₀ complementare. Entrambe le potenze con x₀ fanno sparire le raw.

1. `T(x₀,x₀,y)=0` dà `Σ A_j(y)B_j(x₀)G_j(x₀)=0`, perché le P muoiono (γ₁=γ₂=0, a₃(x₀)=b_i(x₀)=0). Quindi G_j(x₀)=0 per j∈J₊.
2. `T(x₁,x₀,y)=0` dà `Σ A_j(y)B_j(x₁)G_j(x₀)=g₃(x₁)·y x₀`. Il lato sinistro è nello span di A_j con j∈J₀, il destro nello span con j∈J₊. I due span si intersecano in 0, dunque g₃(x₁)=0 e **tutte** le centrali P su x₁ sono zero. Si ha anche G_j(x₀)=0 per j∈J₀, perché B_j(x₁)≠0, ma non serve in seguito.
3. `T(x₀,x₁,y)=0` (ordine inverso) dà `Σ A_j(y)B_j(x₀)G_j(x₁)=0`, quindi G_j(x₁)=0 per j∈J₊. Ora `T(x₁,x₁,y)=0` mostra che la parte **raw** di questo ordine, `C_raw(x₁,x₁,y)`, è contenuta nello span A_{J₀}: le P muoiono e le Q usano soltanto J₀.

## Una riga fisica interna opposta

Per r∈R, dall'ordine `(r,x₀,y)` segue

```
y r x₀ = g₂(r)·y x₀ + u(r)[−k b₁(y)+k q a₃(y)] .
```

Le Q muoiono per a_Q|V=0, b_Q|R=0. Pertanto u è la forma nonzero che misura `r x₀ mod Cx₀` a scala. Il suo duale N per il pairing di traccia è il nilpotente rank1 con **immagine e kernel Cx₀** (in base x₀,x₁, il duale di r↦r₂₁ è E₁₂).

Sia D₀ il kernel raw dentro V. La sua proiezione R₀ in R ha dimensione2 (`dim D₀=3`, intersezione con X una sola retta). La riga S(d,·) per d∈D₀ dà `tr(r_d r_·)`, quindi il duale per traccia di R₀ è precisamente span(u,v); in particolare N∈R₀. Esiste allora un sollevamento `N+x` raw nullo con x∈X. Poiché rank raw(X)=1, `C_raw(N,x₁,y)` è un multiplo di `C_raw(x₁,x₁,y)` e sta nello span A_{J₀}.

D'altro lato `T(N,x₁,y)` ha **soltanto** quel pezzo raw: tutte e tre le gambe P uccidono x₁, e in questo ordine le Q muoiono (a_Q|V=0 e b_Q(N)=0). La traccia vera è `y N x₁`, un multiplo **nonzero** di yx₀, quindi appartiene allo span A_{J₊} e non può stare in A_{J₀}. Contraddizione.

Ne segue che **raw(V)=2 è completamente chiusa** (duale Y analoga); raw(V)<2 impossibile già per K iniettato. Insieme a C726 e C727, un asse raw spento nel doppio P può sopravvivere soltanto con rank raw(X)=1 e im raw(R+X)=3; resta quella carta, non le ali iniettive o il rango22 generale.
