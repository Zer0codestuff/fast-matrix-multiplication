# C447 · Due difetti di flattening nel residuo duale: riduzione a un solo arco

In C361, supponi sia K/n che L/n siano rette nonzero. Scrivi i generatori (normalizzati) r=h+cE13, v=h+bE32. La coordinata h non può essere zero: su quella direzione la quadratica/cubica delle deviazioni a somma zero forzerebbe deviazioni zero ma la slice β_P nonzero. Metti L₀=2h+c y₁ (covettore). H=H₀ ha un piano comune U che contiene L₀ dall'equazione H(r,·)=L₀. Scegli un secondo covettore che annulla r. La matrice con prima riga vincolata ha forma triangolare `L₀²/2+αw⊗L₀+δw²`; il termine skew nonzero impone α≠0, e det(skew)=3 det(sym) (C446) dà δ=2α²/3. Assorbi α in w. Ora H(·,v)=2h+b x₂, L₀(v)=2. Quindi `(2+2w(v)/3)w=b x₂−c y₁`. Se b=c=0, v=r=h implica w(v)=0, impossibile. Altrimenti w è in ⟨x₂,y₁⟩ e w(v)=0, quindi `w=(b x₂−c y₁)/2`.

## Matrici del pencil su spazi 4×4

Con righe (x₁−c h,x₂,y₁,y₂), colonne (y₁,y₂−b h,x₁,x₂), il pencil (x S_P+yβ_Q+zβ_n) è precisamente
```
[x            0  0  0          ]
[z−bc x/3     x  0  −b² x/6    ]
[−c² x/6      0  y   bc x/6    ]
[0            0  0  y          ]
```
Determinante x²y². Normalizza inizialmente con S_P+β_Q (non serve che ogni coefficiente ordinario sia qui nonzero). Le tre matrici normalizzate sono I−D,D,N, dove
```
D = diag(0,0,1,1) + (b²/6)E24 − (bc/6)E34,
N = E21.
```
Commutano. N è un Jordan nonzero sul blocco eigen0 di D. Sul blocco eigen1, D ha Jordan nonzero esattamente quando bc≠0. Normalizza ora con una combinazione generica f₀=(x₀,y₀,z₀), con x₀y₀≠0 e tutti i cinque coefficienti ordinari nonzero. Sul blocco 0 la combinazione f normalizzata è semisemplice esattamente se `(z x₀−x z₀)=0`, e sul blocco 1 se `bc (y x₀−x y₀)=0`. Derivazione: su un blocco λI+μJ con J²=0, la divisione dà (λ/λ₀)I+(μλ₀−λμ₀)/λ₀² J.

## Lemma di compressione concorrente

Una famiglia di matrici 4×4 con decomposizione in 5 coppie, normalizzata a I con tutti i 5 coefficienti attivi, si scrive (T_f=P D_f Q), con diagonal D_f, PQ=I, e QP=I−u vᵀ, vᵀu=1. Scrivi a_f=P D_f u, b_f=vᵀD_f Q. Se tutte le matrici T_f commutano, allora `a_f ⊗ b_g = a_g ⊗ b_f` per ogni f,g. Se uno dei due sistemi a,b è identicamente zero, tutte le matrici si ottengono come restrizione o quoziente simultanei di diagonali su uno spazio invariante, e sono semisemplici. Altrimenti entrambi i sistemi devono avere rango1 e la stessa iperpiano di zero: se a_f,a_g indipendenti, segue b_f=b_g=0 e poi tutti b=0; se hanno rango1 e a_f≠0, b_f dev'essere anche nonzero e l'identità dà b_g la stessa proporzione. Il nucleo comune contiene f₀ e dà una famiglia semisemplice. In particolare nello spazio tridimensionale esiste una direzione semisemplice indipendente da f₀, salvo il caso, già impossibile qui, in cui tutte le matrici sono semisemplici (N non lo è).

**Conseguenza:** bc≠0 è impossibile. Se bc=0, non entrambi zero, il piano semisemplice è esattamente ⟨f₀,Q⟩. Quindi a_Q=b_Q=0; u e v sono autovettori del diagonale D_Q con stesso autovalore λ da vᵀu=1. λ è uno degli autovalori delle due proiezioni di T_Q (0,1/y₀): se non lo fosse, avrebbe un unico posto nel diagonale D_Q e P o Q avrebbe una gamba zero, contrario alle cinque ordinarie nonzero. Tutte le coppie si dividono per i due autovalori e l'unico termine eccedente è sul blocco λ. Se λ=1/y₀, il blocco 0 è decomposto in sole due coppie, ed è quindi diagonalizzabile anche sotto T_n, che dà un Jordan nonzero proprio sul blocco 0. Dunque λ=0, le coppie di β_Q sono due disgiunte, e tutte le altre tre sono sul blocco 0 e coprono S_P e β_n.

Per trasposizione si può scegliere c=0,b≠0. I supporti di queste tre coppie sono precisamente `X × span(y₁, y₂−b h−(b²/6)x₂)` e H è sostenuto da ⟨h,x₂⟩. Non si chiude qui la cubica residua su questo profilo. Resta separatamente anche il caso con un solo difetto.
