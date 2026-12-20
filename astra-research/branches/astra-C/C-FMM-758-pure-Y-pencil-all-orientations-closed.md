# C758 · Chiusa completamente la carta con coordinate raw nulle fuori Y

Contesto residuo C751: tutte le raw vedono Y (asse visibile), F=KXYZ, K≠0. Normalizza ciascuna forma per il suo coefficiente Y: terne `(a_i X+Y+b_i Z)` e `(a'_i X+Y+b'_i Z)`, con pesi s_i,t_i. Coefficiente Y³ fa i prodotti pesati opposti. Restrizioni alle due facce X=0 e Z=0 allineano a'_i=a_i e b'_i=b_{τ(i)} come multinsiemi. Se **qualche a o b è zero**, la normalizzazione combinatoria porta sempre alla stessa carta “Y puro”:

- τ trasposizione: il prodotto differenza è `(a₁−a₂)(b₂−b₁)XZ(Y+a₃X+b₃Z)`, quindi a₃=b₃=0.
- τ 3-ciclo, esattamente un a zero (rinomina a₃=0): il coefficiente X²Z forza b₃=b₁; il 3-ciclo diventa effettivamente una trasposizione, con ultimo fattore fermo.
- τ 3-ciclo, esattamente due a zero (a₂=a₃=0): il prodotto differenza è `a₁(b₂−b₁)XZ(Y+b₃Z)`; forza b₃=0 e si può riallineare ponendo gli Y puri a comune (scambio tra i due a zero), tornando alla trasposizione. Tutti a zero è incompatibile con K≠0. Se lo zero è tra b, si scambiano X,Z solo nell'argomento combinatorio, poi si ritorna agli assi fisici originali.

Dunque si usano le matrici normalizzate

```
F=((a,1,c),(b,1,d),(0,1,0)),
G=((a,1,d),(b,1,c),(0,1,0)).
```

Necessariamente a≠b, c≠d, e c,d≠0: infatti `H_ZZ∝cd(x₃−y₃)` nelle coordinate reciproche di C755, e il Gram fisico esige H_ZZ≠0. Mediante scala di X,Z e simultaneo scambio dei due posti, poni a=c=1, conserva b,d. Il bilancio pesato delle sei forme è esattamente la somma sulle righe `Σ x_{i+1}x_{i+2} F_i−Σ y_{i+1}y_{i+2} G_i=0`. Il Gram richiede `3K₀²(∏x−∏y)=d₀² h_ZZ`, dove d₀=h_XY−h_YX. Qui d è parametro della forma e d₀ lo skew, distinti.

## Stesso orientamento

Calcolo i massimi minori del sistema 5×6 C755 (`fmm_double_triplet_pencil_reciprocal_linear.py` + `fmm_double_triplet_pencil_reciprocal_pureY_mean.py`). Il kernel generico è la retta V (il comune fattore del vettore di minori è 2(1−d)³), con

```
V=( b³+2bd−1,  b³d−2b²−d,  −2b(bd−1),
    b³d+2b−d, b³−2b²d−1,  −2b(b−d) ).
```

I minori possono annullarsi tutti solo in b=d=−1: se b=0 la prima coordinata nonzero; se b≠0, le due coordinate 3,6 nulle forzano bd=1 e b=d, e b=1 è vietato. Sul vettore V il momento pesato del bilancio in Z è `−4 b d (b−1)(b+1)^3(d−1)`; quindi b=0 o −1. Se b=0, V ha due reciproci nulli; se b=−1 e d≠−1, `h_ZZ∝b d (b+1)(d−1)=0`, vietato. Nel solo punto eccezionale b=d=−1, il kernel 2D exact è

```
((r+2s)/3,(r+2s)/3,(4r−s)/3,r,r,s).
```

Qui `d₀=4(r−s)`, e il difetto dell'identità Gram è `256(r−s)^3/9`, quindi nullo soltanto se d₀=0, vietato. Questo chiude lo stesso orientamento.

## Orientamento opposto

Le due righe YZ/ZY e YY del sistema reciproco danno, con Δ=x₃−y₃,

```
x₂=y₁−dΔ,   x₁=y₂−Δ/d,    (1−d−1/d)Δ=0.
```

Poiché h_ZZ∝dΔ≠0, si impone Δ≠0 e `d²−d+1=0`: in particolare d≠±1. La riga skew XZ dà `(d+1)(1−b)y₃+(d−b)Δ=0`. Riscalo Δ=1. Il momento pesato del bilancio in Z dà `y₁+d y₂=(d+1)x₃`; questo segue inserendo i due x₁,x₂ e dividendo per Δ. La condizione radicale C739, dopo tale sostituzione, si riduce a `2(b+1)(d−1)=0`: infatti τ₀=−(1−b)(d+1), K₀=(1−b)(d−1) e il suo lato lineare in y₁,y₂ è `2(b−1)(y₁+d y₂)`. Quindi b=−1; dalla riga XZ segue y₃=−1/2,x₃=1/2. Ma il bilancio in X diventa `[(x₂−x₁)+(y₂−y₁)]/2= (1/d−d)/2 ≠0`. Contraddizione.

Conclusione: **chiuse tutte le carte con coordinate nulle fuori Y**. Il solo possibile ramo con ala spenta rimane ora il pencil generico C734 senza nessuna coordinata nulla, con orientamento relativo uguale (l'opposto è chiuso C755). Nessuna conclusione per ali iniettive, altre firme o rank22 generale.
