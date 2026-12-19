# C-FMM-236 · Nel caso reale μ₁=μ₂=0, U unilaterale, si esclude g=0
 
Con le notazioni C220, se g=0 sui reali il blocco R(s) è proporzionale a r∈R. Dato che tutte le quattro v_j P-only si annullano su Y e su r, **si annullano anche su s**. Per definizione del kernel destro anche w_j(s)=0. Il vettore X₁ nonzero è in ker ℓ, quindi sia l'orbita eccezionale sia il cubo si annullano su X₁.
 
Valuta la formula in (z,X₁,s), per z∈Y. Il tensore target è tr(z X₁ s)=0 perché z X₁ è multiplo di Q e s∈R+Y. Nelle quattro orbite P-only si annullano rispettivamente i fattori w_j(s), v_j(z), v_j(s) nei tre versi. Nelle due orbite Q sopravvive solo `Σ_i y_i(z)x_i(X₁)t_i(s)`. Le y_i formano una base su Y, così ciascun coefficiente `x_i(X₁)t_i(s)` è zero.
 
Ora considera la cubica in s+λX₁. Quattro orbite P-only assenti: entrambi i vettori sono nel kernel destro delle loro w_j. Il cubo e l'eccezione non variano con λ. Il coefficiente lineare delle orbite Q è `3Σ_i t_i(s)y_i(s)x_i(X₁)=0`, perché x_i(s)=0. Dunque deve annullarsi il coefficiente lineare del target `3tr(s²X₁)=3 y_s R(s) X₁`. Il vettore y_s è nonzero (C220: nel kernel parametrizzato, x(s)=0 non coincide con y(s)=0) e annulla X₁. Perciò `R(s) X₁∈span(X₁)`: R(s) ha un autovettore reale, incompatibile con tr(R(s)²)<0 per un 2×2 traceless reale (C217).
 
Rimane un solo tipo reale in questo ramo: μ₁=μ₂=0, U unilaterale (o suo trasposto), g=1/(3γ), X₁ misto rispetto agli assi delle due orbite Q. **Non è un'esclusione del tipo residuo o dell'intero caso p7.**
