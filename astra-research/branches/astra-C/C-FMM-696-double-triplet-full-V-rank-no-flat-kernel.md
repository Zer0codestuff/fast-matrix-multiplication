# C696 · Doppia tripla P: una carta 4D non può annullare tutto il pairing skew del kernel

Contesto C636, doppia tripla sul grande P, non si assume h_out=0; Q è il cubo puro, V=R+X, e tre ordinarie P-only. Chiama U l'immagine di V nelle sei forme raw. Se **dim U=4**, allora le tre b_i|K (K=ker a_i|V) hanno rango almeno 1. In combinazione con C695, se c'è un x₀ raw spento e α_i=a_i(x₀), **l'intero supporto 3 con dim span(b_i|V)=2 è impossibile** in questa carta. Il risultato è duale su Y.

## Dimostrazione

L'ambiente raw E è l'iperpiano 5D `Γ₁ Σf_i+Γ₂ Σg_i=0`, Γ₁+Γ₂=2. Il bilineare H_P è dato da `Σ_j Γ_j/3·Σ_i f_{j,i}⊗f_{j,i+1}` con indici mod3, e Ω=H_P−H_P^t. Sui due piani a media zero la forma Ω è simplettica nondegenere (blocco 2D ciascuno). Il suo radicale in E è la coordinata media, generata da `e=(1,1,1;−λ,−λ,−λ)` dove λ=Γ₁/Γ₂.

Supponi b_i|K=0 tutti. Come in C695, Ω(K,U)=0 nelle coordinate raw. K vi si inietta (C636). Su un U di dimensione4 il rango di Ω è almeno 2 (isotropo massimo dim3 in E), dunque l'immagine di K coincide col radicale del pairing Ω|U. Inoltre e∈U: altrimenti U proietterebbe isomorficamente sui due piani simplettici e non avrebbe radicale. Quindi e appartiene all'immagine di K. La cubica raw su e vale `Γ₁(1−λ²)`; quella fisica su V è zero. Segue λ=1 (λ=−1 vietato), perciò Γ₁=Γ₂=1 e `e=(1,1,1;−1,−1,−1)`.

Completa e nella copia raw di K con ν=(p,q) a medie separate zero. La forma `Ω(ν,·)` è nonzero su E e il suo kernel è esattamente U. Chiama p e q vettori a tre coordinate. Sul blocco p, il funzionale ha vettore proporzionale a `Jp=(p_{i−1}−p_{i+1})_i`; sul blocco q analogamente Jq, stesso segno. Lo skew J è invertibile sulle medie zero, con due rette proprie (1,ω,ω²) e (1,ω²,ω).

Ogni ordinaria P contribuisce zero su K²×V e sui suoi ordini perché sia a_i sia b_i annullano K. Ogni ordinaria Q ha a_i|V=0 e il cubo è puro. Quindi le due triple raw devono realizzare l'intera traccia vera su K²×V. La traccia simmetrica nei due argomenti K è zero, poiché su V rimane solo sl₂ e r s+s r è scalare per r,s∈sl₂. In coordinate raw, la somma degli ordini (e,ν,z) e (ν,e,z) dà il funzionale con vettori (−p,q)/3: ad es. la coppia p_i+p_{i+1}=−p_{i+2}. Questo deve annullare U, cioè essere proporzionale a (Jp,Jq) su E. Le due coppie di vettori hanno somma zero separatamente, perciò l'uguaglianza su E si innalza a uguaglianza di vettori a sei entrate (l'unica differenza possibile è normale costante e quindi zero). Ogni blocco di ν nonzero è dunque autovettore di J.

Ora la traccia vera su (ν,ν,z) è ancora zero. Nel blocco nonzero p di ν, l'ordinata raw ha funzionale `p_i p_{i+1}` nella coordinata `z_{i+2}`; poiché p è un autovettore Fourier, si tratta di (p_i²)_i nella coordinata naturale, a fattore 1/3. Questa è la retta Fourier **opposta** a p. Anche sul blocco q vale lo stesso o zero. I vettori hanno di nuovo somme separate zero, quindi il funzionale non può essere proporzionale a (Jp,Jq) nell'iperpiano E, guardando un qualunque blocco nonzero. Non può annullare U. Contraddizione.

Nota: la sola alternanza valutata con e non basta, perché inserire e dà il segno opposto sulle due triple. Sono il momento simmetrico misto `eν` e il quadratico `ν²` a distinguere esattamente le due rette di Fourier. Nessun uso di floating point, nessuna conclusione per dim U≤3 o per il profilo rank22 globale.
