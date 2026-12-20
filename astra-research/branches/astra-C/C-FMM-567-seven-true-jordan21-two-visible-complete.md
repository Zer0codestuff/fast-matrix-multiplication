# C567 · Jordan(2)+1: chiuso tutto il profilo con due triple visibili su N

Residuo C548, C558, C563: entrambe le triple visibili su N, e la retta proiettata r̄ è genuinamente mista dentro ⟨X₁,Y₂⟩ e ρ=−1. Le slice isolanti f_i sono invertibili; poni t_i=q(f_i)/p(f_i), dunque t₂=−t₁ nonzero. Siano r,s generatori di K∩D0 e L∩D0. Normalizza lo stesso coefficiente X₁ nonzero (possibile per il legame f_i r̄∥s̄ f_i). Entrambi r e s appartengono a `⟨N,X₁,Y₂⟩`, algebra nilpotente di quadrato ⟨N⟩ e cubo zero. In particolare i loro pairing diagonali su entrambe le slice isolanti sono zero.

Per ciascuna i, `H_i(r,N)=H_i(N,s)=0`; da `H_i(r,r)=H_i(s,s)=0` segue che r e s occupano una sola coordinata Fourier. Siccome la tripla vede N e le valutazioni su r,s non sono nulle, entrambe occupano **la stessa** coordinata (quella vista da N; se N vedesse ambo le coordinate, nessuna di r/s potrebbe occupare una sola senza violare il pairing con N). Scrivi U_i per la forma Fourier attiva, V_i per l'altra. Da pure slice:
`H_i(r,·)|D0` a scala `β_{f_i}(r,·)` e `H_i(·,s)|D0` a stessa scala `β_{f_i}(·,s)`.
Sulle due righe proporzionali confronta il coefficiente di `Y₁*`: nel vero pairing il rapporto secondo/primo è `q_i/p_i=t_i` perché r,s hanno lo stesso coefficiente X₁. Nel pairing Fourier è `η_i U_i(s)/U_i(r)` con `η_i∈{ω,ω²}`. Quindi `U_i(s)^3=t_i³ U_i(r)^3`.

Sulle cubiche in r e in s, le ordinarie si annullano per K/L, cubo e medie svaniscono su D0, e la vera traccia è zero. Restano
`Γ₁ U₁(r)^3+Γ₂ U₂(r)^3=0` e `Γ₁ U₁(s)^3+Γ₂ U₂(s)^3=0`.
Ma t₂³=−t₁³ e t₁≠0; il sistema diagonale 2×2 costringe entrambe le quantità `Γ_i U_i(r)^3` a zero, impossibile.

**Conclusione:** le due triple visibili sono impossibili anche nell'ultima collisione. Nel profilo Jordan(2)+1 p7 F2 nonalgebra, dopo C535/C538/C540/C558/C563/C567, l'unico residuo è **due triple delle quali esattamente una vede N** (e il cubo). Nessun lower bound globale su rank22.
