# C565 · Due righe ripetute + potenza pura: ostruzione anchor anche senza concisione residua

Sia T conciso nella modalità A di dim d; mira a escludere rango r e poni `k=r−d+1`, t=d−1. Cerca covettori indipendenti ℓ,q sulle coordinate y delle slice, due righe fisse u₁,u₂, due vettori colonna indipendenti c₁,c₂, con

`u₁T(y)=q(y)c₁`, `u₂T(y)=q(y)c₂` su ℓ(y)=0.

Sia P la proiezione della modalità colonna che uccide `span(c₁,c₂)`. Se **ℓ(y)^k appartiene allo span dei minori k×k di `T(y)P`**, allora `rank(T)>r`.

## Dimostrazione

Un'ipotetica formula r genera una base duale di anchor, ciascuno con ≤k addendi accesi. Uno degli anchor x ha ℓ(x)≠0; normalizza ℓ(x)=1. Per l'identità di minori `rank(T(x)P)≥k`, dunque X=T(x) ha rank k, e c₁,c₂ restano indipendenti modulo il supporto riga di X. Questo è l'anchor di rango pieno del C536.

Sia V₀ lo spazio di y con T(y) appoggiata al solo blocco interno, uguale al kernel della doppia osservazione Π_XT. `X=B C^T` con B,C a k colonne indipendenti; per y∈V₀ scrivi `T(y)=B M_y C^T`. Dopo la proiezione P, `T(x+s y)P=B(I+sM_y) C^T P`; **tutti** i k-minori scalano dello stesso determinante. Dalla relazione polinomiale di ℓ^k e ℓ(x)=1 segue

`det(I+sM_y) = (1+s ℓ(y))^k`.

Quindi l'unico autovalore di M_y è ℓ(y); qualunque M_y semisemplice è scalare 
(anche su chiusura algebrica). Il parametro R del lemma C543 vale dunque precisamente 1: lo span dei termini spenti dopo proiezione ha dimensione esattamente quella dell'immagine Z di Π_XT, e i termini stessi stanno in Z e lo generano. Sono singolarmente rank-one in entrambe le osservazioni.

Usa il complemento ℓ(y)=0 al vettore x. Per ogni y ivi, le due righe osservate sul kernel destro X sono q(y)c₁ e q(y)c₂ ristrette al kernel, indipendenti se q(y)≠0. Dunque ogni punto parziale rank-one in Z deve soddisfare q(y)=0. La condizione scende a un funzionale nonzero su Z: se y∈V₀∩ker ℓ, il blocco osservato è zero e quindi q(y)=0, mentre q non è identicamente zero sul complemento. La base di termini proiettati non può generare Z. Contraddizione.

Nota: lo scout modulare del lemma è solo scout. Per un certificato caratteristica zero occorre il witness esatto a coefficienti razionali di ℓ^k nella span dei minori, non soltanto un rango modulare.
