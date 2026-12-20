# C726 · Chiusura completa dell’ala singolare raw 4D nel doppio P con difetto

Contesto p7 F2 split all-active, due triple sul P grande e cubo puro Q. Se un asse x₀ in X annulla tutte e sei forme raw e `dim im raw(R+X)=4`, **non può esistere alcuna formula su C**. C708/C712/C725 avevano chiuso tutte le carte eccetto quella a due triple piene e punto singolare visibile, con λ≠1; qui chiudo anche questa. Il duale vale per Y. Rimangono altri profili, eventualmente ala raw singolare di rango ≤3, e le carte ad ali iniettive.

## Normalizzazione e cubico controllabile

Sia z=μe+ν il punto di C713/C714; μ≠0, quindi riscalo μ=1. Sia t il parametro spettrale così riscalato. Pongo λ=Γ_f/Γ_g, `D=1−λ²`, `A=ab=1−t²`, `B=cd=λ²−t²`, `L=(1+λ)/2`. Qui λ, A, B, D sono tutti nonzero; a,b,c,d sono le coordinate Fourier centrate di ν, nonzero tutte. Il sistema C713 dà

```
a³=(1−t)A, b³=(1+t)A,
c³=(−λ−t)B, d³=(−λ+t)B.
```

La relazione di U nel centrato è la normale simplettica di ν, dunque scelgo coordinate m,x,y,s col solito Fourier:

```
f_+=a x, f_−=b x+s/a; g_+=c y, g_−=d y−λs/c,
medie m e −λm.
```

Divido il cubico raw per Γ_f. Risulta `F=D m³−3m Q+F₃`, con

```
Q=A x²−B y²+(x+λy)s,
F₃=2A x³−2B y³+3(1+t)x²s−3(−λ+t)y²s
   +3/(1−t)·xs²+3λ/(−λ−t)·ys²
   +[1/((1−t) A)−λ²/((−λ−t) B)] s³.
```

Passo a coordinate `(M,X,Y,s)` con `m=M+Y,x=X+Y,y=Y`: allora z è l'asse Y, N è X=s=0. La forma Hessiana di C714 è `β∥b₀=D M−A X−L s`. Le due a₃,b₃ stanno nel piano span(X,s). La cubica da rappresentare soddisfa necessariamente `F∈ b₀²·U*+a₃ b₃·U*` per la forma tangente C710. Scrivo `F=F₀(M,X,s)+Y H(M,X,s)` (l'assenza di termini Y²,Y³ si verifica dall'espansione) e

```
Q₁(X,s)=H−(3/D)b₀².
```

Nell'eventuale rappresentazione, il coefficiente 3/D è forzato dal termine M² di H, poiché a₃b₃ non contiene M. Quindi `Q₁∝a₃b₃` se Q₁ è nonzero. Sono conseguenze necessarie: `F₀|_{b₀=0}` dev'essere divisibile per Q₁ e il primo jet `(∂_M F₀)|_{b₀=0}` dev'essere multiplo di Q₁ (il termine b₀² e la sua derivata svaniscono in b₀=0).

## Identità di esclusione, con tutti i denominatori controllati

Il verificatore simbolico `fmm_double_triplet_visible_cubic_factor.py` espande le formule sopra. Sia Z₁ il primo jet. Il minore dei coefficienti monomiali X² e Xs di Z₁ e Q₁ vale

```
−18 t (t−λ)(λ+t)(t−1)(t+1) / ((λ−1)(λ+1)).
```

I fattori t±1 e t±λ nonzero seguono da A B≠0, e λ±1 nonzero da D≠0. Dunque t≠0 rende Q₁ nonzero e i due quadrati nonproporzionali, esclusione. Non si divide per il coefficiente principale di nessun quadrato, quindi include i sottocasi con s² assente.

Se t=0, invece,

```
Q₁=3[2λX+(λ+1)s]²/[4(λ−1)(λ+1)].
∂_s(F₀|_{b₀=0}) sulla retta s=−2λX/(λ+1) = 3λX²/(λ+1) ≠0.
```

Dunque il cubico non può avere il fattore quadrato richiesto nemmeno nel caso nilpotente. Le identità sono in caratteristica zero e non richiedono un'approssimazione o una ricerca parametrica. **Questa è la completa chiusura dell'ala raw singolare di dimensione 4 nella firma indicata**; in W5 può ancora esistere un asse spento se im raw(R+X)≤3, e non si conclude nulla per ali iniettive o rank22 nonciclico.
