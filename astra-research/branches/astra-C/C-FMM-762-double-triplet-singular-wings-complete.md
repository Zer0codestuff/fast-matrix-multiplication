# C762 · Completa l'esclusione di ogni ala singolare nel doppio P con difetto

Contesto p7 F2 split h_out=1 all-active, due triplette sul nodo grande P e cubo puro Q. **Entrambe le mappe raw sulle ali X,Y devono essere iniettive.** In particolare questa chiusura include qualunque rank raw(V) se esiste un asse esterno spento. Non esclude le due ali iniettive, altre firme o la decomposizione MM3 rank22 generale.

## Ultima carta: pencil nonzero generico, stesso orientamento

Raccordo precedente: raw(V)=4 chiusa C726, ala interamente zero C727; raw(V)=2 chiusa C744, raw(V)<2 impossibile per K. Raw(V)=3: C728/C731 chiudono dim B≤1 e supporto α di tre; C732 chiude Type I; C746/C747 chiudono Type II simmetrica; C749 chiude i tre fattori dipendenti, C750/C751 i gradi uno e due sull'asse visibile. C758 esclude le coordinate raw nulle fuori Y, C755 esclude l'orientamento opposto generico. Resta esattamente il pencil C734 con stessa orientazione, tre fattori indipendenti, tutti i coefficienti raw nonzero. C735 forza i tre rapporti della restrizione alla faccia YZ come immagine affine della terna 1,ω,ω².

Normalizza ora ognuna delle sei forme per il suo coefficiente Y, e allinea le tre direzioni YZ dei due blocchi. Sia ω un cubo primitivo, scelto nel verso in cui i rapporti `r_i=C+D ω^i` (D≠0) sono ordinati. La normal form di C734, dopo questo allineamento ciclico (ρ=τ⁻¹, orientamento preservato), è

```
F_i = t_i X+Y+r_i Z,
G_i = t_{i+1} X+Y+r_i Z,
t_i = J+U ω^i+V ω^{-i}.
```

Come in C755, coi due blocchi fisici s_i F_i,t'_i G_i poni `P=Γ_f∏s_i=−Γ_g∏t'_i≠0`, `x_i=1/s_i`, `y_i=1/t'_i`. Si usa `H=(P/3) h`, `F_raw=P K₀ XYZ`, `τ=(P/3) τ₀`; le entries h sono lineari in x,y e il bilancio delle sei raw è `Σ x_{i+1}x_{i+2} F_i−Σ y_{i+1}y_{i+2} G_i=0`. Dalla stessa orientazione ed `h_YY=h_YZ=h_ZY=0`, la differenza x−y è in **C(ω^i)_i**: i due covettori indipendenti sono la media e il momento `Σ r_i(x_i−y_i)`. Scrivo

```
x_i=A+B ω^i+C' ω^{-i},
y_i=A+(B−Δ)ω^i+C' ω^{-i}.
```

Δ nonzero: altrimenti h_ZZ=0, impossibile dalla condizione Gram C739. I coefficienti Fourier del prodotto delle altre due coordinate di x sono `(A²−BC', C'²−AB, B²−AC')`; per y sostituire B−Δ. Dal bilancio lungo Y la differenza dei termini medi dà Δ C'=0, dunque C'=0; da quello lungo Z si ricava `(2B−Δ)Δ=0` perché D≠0. Dunque **x_i=A+Bω^i, y_i=A−Bω^i**, B≠0.

## Residuo fisico nonzero

Basta l'identità di radicale C739, non il Gram nel passo finale. Il verificatore `fmm_double_triplet_equilateral_fourier.py` (output `C-FMM-762-equilateral-fourier.log`) espande le due matrici F,G, i sei prodotti reciproci e i determinanti. Pone `d₀=h_XY−h_YX`, `S₀=h_XY+h_YX`. Si ottiene, con ω=(-1+sqrt(−3))/2,

```
K₀ = 6 D V(3+sqrt(−3))/[(-1+sqrt(−3))(1+sqrt(−3))],
d₀ τ₀ − K₀ S₀ = −36 B D V²(3+sqrt(−3))/(1+sqrt(−3)).
```

D,B nonzero per i passi sopra; V≠0 perché K₀≠0. Quindi `d₀ τ₀ = K₀ S₀` necessaria per l'alternante fisico di sl₂ è violata. Scegliere l'altra radice primitiva coniuga le costanti, nessun altro caso. Non si dividono minor, det delle terne o formule orientate tradizionali: anche le specializzazioni del conico con determinate nulle rimangono coperte dalla riduzione Fourier.

**Risultato:** nel doppio P e2+cubo con difetto sopra ℂ, rank raw(X)=rank raw(Y)=2 è necessario. Nel precedente h_out=0 il doppio P era già completamente chiuso (C635). La ricerca successiva deve trattare la carta **entrambe le ali iniettive**, non dichiarare rank22 impossibile in generale.
