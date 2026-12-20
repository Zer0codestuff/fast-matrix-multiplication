# C570 · Diagonale p7 F2, kernel piani: resta soltanto una collisione a 3-ciclo

Stesso regime C569 con f_i invertibili e K0,L0 di dim2, ma senza spettro semplice. Sia B=f₂⁻¹ f₁ (diagonale con tre autovalori distinti, perché f_i sono direzioni distinte e il rapporto è Möbius noncostante su tre punti distinti). Le identità danno `B K0 B⁻¹=K0` e `L0=f₁K0 f₁⁻¹`. La β_{f_i} ristretta a K0² è nondegenere; essendo invariante per Ad(B), accoppia solo autovalori reciproci. Sull'offdiagonale non c'è autovalore 1. Se K0 è nell'autovalore −1, quell'autospazio è precisamente un piano reciproco di unità (al più due b_j sono opposti), e vale C569. Altrimenti K0 ha una retta r con autovalore λ≠±1 e l'altra con λ⁻¹.

## Il rapporto cubico forza λ³=1

Per r'=`f₁ r f₁⁻¹` si ha `r'=λ f₂ r f₂⁻¹`. I pairing veri diagonali su r e r′ sono entrambi nulli, perché l'autovalore è λ e λ²≠1. Le rispettive valutazioni Fourier sulle due forme di ciascuna tripla sono nonzero per iniettività e dunque occupano ciascuna una sola coordinata. Dalle righe isolanti si ha

`H₁(·,r′)=H₁(r,·)`, `H₂(·,r′)=λ H₂(r,·)`

su D0, quindi in ciascuna tripletta r e r′ occupano la stessa forma Fourier U_i (l'altra è il covettore nella riga risultante). Il rapporto cubico `U_i(r′)^3/U_i(r)^3` vale 1 per i=1 e λ³ per i=2, poiché il passaggio da riga a colonna produce solo fattori cubici unitari. Nelle cubiche su r e r′, ordinarie e medie/cubo svaniscono; la vera `tr(r³)=tr(r′³)` per coniugazione. Sottrai le due identità e ottieni `(λ³−1)Γ₂ U₂(r)^3=0`. Quindi λ è una radice cubica primitiva.

Se l'autospazio λ ha dim1, l'inverso ha anch'esso dim1, e C569 chiude il piano reciproco. Se dim≥2, le frecce di rapporto λ hanno al più una entrante e una uscente per vertice (autovalori di B distinti); le due frecce formano una catena su 3 vertici, e λ³=1 forza la terza freccia che chiude il ciclo. Quindi **spettro B = γ{1,ω,ω²}**, e K0 usa una retta in ciascuno dei due cicli reciproci, almeno una mista perché il piano puro è già escluso.

## Parametri dei nodi nel residuo di collisione

Normalizza i nodi delle triple α₁=1, α₂=−1 per trasformazione affine di A. Scegli f₁=A+I,f₂=A−I e τ=γ³. Siccome entrambi invertibili, τ è finito nonzero; τ≠1 perché l'Möbius (a+1)/(a−1) sui tre autovalori finiti a_j non può valere 1. Gli autovalori a_j sono le tre radici distinte di

`x³+3u x²+3x+u`, `u=(1+τ)/(1−τ)`, `u≠±1`.

Il nodo del cubo β deve essere `−3u`: infatti i momenti fino a grado 3 equivalgono, al vincolo cubico della Lagrange, a `tr((A²−I)(A−βI))=−9(u²−1)(3u+β)=0`. Risolvendo i primi tre momenti si ottengono `Γ₁=(β+3)/(β−1)`, `Γ₂=(β−3)/(β+1)`, `Γ₃=(β²−9)/(β²−1)`; β≠±1 dai nodi distinti, β≠±3 da u≠±1. Sono semplici vincoli necessari, **non** un'esclusione o una formula.

Restano nel caso piani invertibile il solo 3-ciclo genuinamente misto, più i profili con dimensioni minori o slice non invertibili estranei a C570.
