# C634 · Ogni mappa esterna singolare è impossibile nel doppio P W4

**Su C, perimetro C503/C584:** MM3 p7 F2 split h_out=0, doppio P grande e Q piccolo, W=4. C630 già esclude mappa esterna nulla; qui si esclude rango uno, senza ipotesi sul tipo dei due kernel o sul rango dell'altra mappa. Quindi in questo residuo entrambe le mappe devono essere invertibili.

Supponi ψ di rango 1; scrivi V=R+X. Scegli x₀≠0 in X con M(x₀)=0 (la mappa M|X ha rango rank ψ dalla disgiunzione covariante). Con le tre P-only normalizzate g_i(P)=1:
- Per ogni z∈V, S_P(x₀,z)=S_P(z,x₀)=0 (il pairing vero V×X o X×V è zero e M(x₀)=0). Su questi blocchi Q non compare. L'indipendenza delle a_i su V dà **b_i(x₀)=0** per ogni i; inoltre `Σ α_i b_i|V=0` con `α_i=a_i(x₀)`.
- Il blocco S_P(x₀,Y)=β_P(x₀,Y) è nonzero, quindi α≠0. Dalla C630, D delle coordinate `[C₁,C₂,Z]|V=A_P|V D` ha rango 2 e le righe nonzero appartengono a esattamente due nodi conici. Poiché C₁,C₂,Z annullano x₀, vale αᵗD=0. Restano **solo** due combinatorie: α supportato da un unico indice inattivo (riga di D zero); oppure α supportato dai due indici dello stesso nodo (tutte le righe nonzero). In ogni indice attivo b_i(K)≠0.
- Per z,z'∈V, T(x₀,z,z')=0: nel vero prodotto manca Y e c'è almeno un X, dunque la traccia è zero; i centrati muoiono su x₀; le Q hanno sinistra in Y*, quindi muoiono in tutti gli ordini. Dato b_i(x₀)=0, resta
  `Σ α_i b_i(z) g_i(z') + Σ a_i(z)b_i(z')g_i(x₀)=0`.

### Supporto 1

Per l'unico i₀, b_{i₀}|V=0 dalla prima identità. Il primo addendo è quindi nullo per tutti z,z'. Dall'indipendenza delle a_i su V, g_i(x₀)=0 per i due indici attivi, perché b_i(K)≠0. In ordine (r,x₀,y), r∈R, y∈Y, il centrato muore e Q non compare: resta **solo** `α_{i₀} b_{i₀}(y) g_{i₀}(r)`. Un fattore con g_{i₀}(x₀) eventualmente nonzero non contribuisce perché b_{i₀}(r)=0.

### Supporto 2

Per i₁,i₂ dello stesso nodo, `α_{i₁} b_{i₁}|V=−α_{i₂} b_{i₂}|V≠0`. Prendi z∈K con b_{i₁}(z)≠0. Poiché tutte le a_i(z)=0, l'identità sopra forza **g_{i₁}|V=g_{i₂}|V**. Il primo addendo si annulla per tutti z,z'; l'indipendenza delle a_i e b_i(K)≠0 per tutti e tre dà g_i(x₀)=0 per tutti. L'ordine (r,x₀,y) resta dunque `(α_{i₁} b_{i₁}(y)+α_{i₂} b_{i₂}(y)) g_{i₁}(r)`.

In entrambi i casi il fattore lineare in y è esattamente S_P(x₀,y)=y x₀, e il vero T(r,x₀,y) è y r x₀. Segue r x₀∈C x₀ **per ogni** r∈sl₂, impossibile: la rappresentazione naturale di sl₂ sulle colonne di dimensione 2 non ha una retta invariante (bastano i due fuori diagonale E₁₂,E₂₁). La dimostrazione duale esclude rank φ=1.

La precedente pista C633 sui soli autovalori di un elemento non serve: l'identità su V³ ottiene una stessa retta invariante per tutto sl₂. Con C613+C625 rimane soltanto il tipo entrambi scambiati invertibile, attualmente in replay C628/C631/C632. Nessuna affermazione globale su rank22.
