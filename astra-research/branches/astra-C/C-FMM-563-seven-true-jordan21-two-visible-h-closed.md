# C563 · Jordan(2)+1 con due triple visibili: anche l'autoretta h è esclusa

Riprendi C548. Due triple visibili, r e s le due rette di K∩D0 e L∩D0, supponi entrambe proiettate sulla retta h in D0/n. Normalizza `r=h+aN`, `s=h+bN`, ed usa le due slice isolanti invertibili f_i (rapporti `q_i/p_i` distinti). Su D0 il pairing vero soddisfa `β_{f_i}(r,·)=β_{f_i}(·,s)=2 p_i h*`, perché h commuta con f_i modulo n e n è radicale. Da r∈K,s∈L, ne segue
`H_i(r,·)|D0 = H_i(·,s)|D0`.
La i-esima tripla vede N; per C548, le sue **due forme Fourier sono indipendenti già su D0**. Dunque l'uguaglianza delle due combinazioni lineari implica che i loro due coefficienti siano uguali, e in particolare `H_i(r,·)=H_i(·,s)` su **tutto D**, non solo D0. Le medie e il cubo sono in G e annullano r,s, quindi la stessa identità si trasferisce alla vera slice su tutto D:
`β_{f_i}(r,·)=β_{f_i}(·,s)`.

Ora su M₃ usa `f_i=p_i P+q_i Q+(q_i−p_i)N`, `Nh=−N`, `hN=N`. Il vettore `f_i r−s f_i` è
`[p_i(a−b)−2(q_i−p_i)] N`.
Il suo covettore tramite traccia su D deve essere zero, ma `tr(N·)=w` è nonzero su D. Quindi `a−b=2(q_i/p_i−1)` per entrambi i, impossibile.

**Conclusione:** in tutto il profilo Jordan(2)+1 a due triple visibili, combinato con C558, sopravvive soltanto l'autoretta genuinamente mista dentro ⟨X₁,Y₂⟩ alla collisione ρ=−1. Il caso esattamente una tripla visibile rimane separato.
