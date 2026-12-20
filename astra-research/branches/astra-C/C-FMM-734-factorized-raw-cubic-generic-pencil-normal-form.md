# C734 · Cubico raw fattorizzato: normalizzazione del pencil generico a tre triangoli

È uno scout per C733. Considero solo la carta aperta con i tre fattori di F raw `β,w,g₂₀` indipendenti, e tutti i coefficienti delle sei forme raw nonzero rispetto alle coordinate `X=β,Y=w,Z=g₂₀`. La cubica è nonzero `KXYZ`, somma pesata dei due prodotti raw. Normalizza ciascuna forma per il suo coefficiente X: primi tre punti `(1,a_i,b_i)`, altri tre `(1,a'_i,b'_i)`, con fattori scalari nonzero s_i,t_i. Coefficiente X³ forza i due pesi dei prodotti opposti, dunque lungo ogni piano coordinato i due prodotti *normalizzati* coincidono. Su Z=0 permuta il secondo gruppo per rendere `a'_i=a_i`. Su Y=0 ottieni `b'_i=b_{τ(i)}`. Su X=0 i rapporti `b_{τ(i)}/a_i` sono una permutazione ρ dei rapporti `b_i/a_i`.

Se τ è l'identità, i due prodotti coincidono già. Se è una trasposizione, cancella dal multinsieme dei rapporti l'indice fisso: per i due restanti o coincidono i b scambiati (stessi fattori), oppure coincidono gli a dei due scambiati (stessi fattori in ordine opposto). Dunque solo τ un 3-ciclo dà cubico nonzero. Rinomina τ=(123). Se ρ=id, tutti i b coincidono; se ρ=τ, tutti gli a coincidono: entrambi danno cubico zero. Se ρ è una trasposizione, l'indice fisso impone un'uguaglianza di due b adiacenti e l'altro confronto una uguaglianza di due a adiacenti; i due prodotti normalizzati allora si riscrivono come lo stesso multinsieme. Esempio ρ=(12): l'indice fisso 3 impone b₁=b₃; l'indice 1 impone b₂/a₁=b₂/a₂ quindi a₁=a₂; si permutano i fattori 1,2. Gli altri casi per rotazione.

Resta esattamente `ρ=τ^(−1)`, da cui `b₂/b₃=a₁/a₃`, `b₃/b₁=a₂/a₁`. Scalando Y,Z, pongo `a=(1,p,q)`, `b=(1,p/q,p)` per p,q≠0. Dunque la carta aperta è

```
f_i = s_i( X+a_i Y+b_i Z ),
g_i = t_i( X+a_i Y+b_{i+1} Z ),
a=(1,p,q), b=(1,p/q,p),
Γ_f s₁s₂s₃ + Γ_g t₁t₂t₃=0.
```

La differenza dei due prodotti normalizzati è esattamente `XYZ·(p−1)(p−q)(q−1)/q` (verificato simbolicamente), dunque p≠1, q≠1, p≠q. I determinanti delle due matrici di forme sono invece `(p²q−3pq+p+q²)/q` e `−(p²+pq²−3pq+q)/q`; se si vuole invertire una delle due terne, la carta determinante zero richiede un trattamento separato. Per il bilineare H le permutazioni di etichetta possono invertire indipendentemente i due 3-cicli; basta tenere il segno relativo. Restano da imporre il bilancio pesato delle sei forme, `H(Y,Y)=H(Y,Z)=H(Z,Y)=0` dalla retta esterna, e `H(X,Z)=H(Z,X)` dallo skew; scoperta di una **normalizzazione**, non un'esclusione, e non copre coefficienti raw zero o fattori β,w,g₂₀ dipendenti.
