# C733 · Type II raw 3D skew: il cubico si fattorizza nelle due direzioni skew e una forma Borel

Contesto della sola carta skew Type II C732, dim U=3. La forma interna β è raw, e `w=u−k b₃` è anch'essa raw: entrambe annullano x₀ e d₀ per C732, che generano tutto il kernel raw D₀ in V. Le due forme sono indipendenti, e b₃ **non** è raw perché `k b₃(d₀)=u(d₀)≠0`. Su V*, U* ha complemento generato da b₃ e a₁: b₃ annulla x₀ ma non d₀; a₁(x₀)=1.

La relazione del cubico (a scale e segni non rilevanti) si scrive

`F_raw/β = w g₂+k b₃ v`, con `v=g₂+g₃−γ₃ a₁`.

Il membro di sinistra è in Sym² U* (perché β raw, F nonzero e fattorizzazione in un anello polinomiale). Nel complemento scelto, confronta i cinque tipi di termini con almeno un fattore esterno a U*: se `g₂=g₂₀+σ b₃+τ a₁` e `v=v₀+σ' b₃+τ' a₁`, i coefficienti delle pure diagonali (b₃²) e del misto (a₁ b₃) impongono σ'=τ'=0. Il misto a₁×U* impone τ=0. Infine il misto b₃×U* impone `v₀=−(σ/k) w`. Quindi

```
g₂=g₂₀+σ b₃,     v=−(σ/k)w,      F_raw∥ β w g₂₀.
```

In particolare l'intero cubico raw è prodotto di tre forme, con due che generano esattamente il supporto skew. Il wedge ordinario, sostituendo nelle forme C732, è `(w+2k b₃)∧β∧g₂₀` a scala. β e g₂₀ sono indipendenti: altrimenti il wedge ordinario sparirebbe e il supporto del wedge vero dovrebbe essere raw, che non è R*. Ogni 3-forma raw su U* contiene β∧g₂₀, dunque la vera alternanza deve ancorarsi allo stesso 2-piano. **g₂₀ è perciò una forma fisica interna R*.** Entrambe β e g₂₀ annullano r₀, essendo interne e raw; ne segue `span(β,g₂₀)=R*∩U*=ann_R(r₀)`, il piano Borel nel duale R*, con β normale nilpotente. Questo vincola il terzo fattore algebrico: non è una generica forma raw.

Queste identità riducono la carta skew a una sezione trilineare esplicita con cubico fattorizzato β·w·g₂₀, ma non chiudono la compatibilità fisica; nessuna affermazione globale rank22.
