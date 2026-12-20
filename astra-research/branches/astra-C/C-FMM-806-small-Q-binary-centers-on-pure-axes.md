# C806 · Binaria Q interna accoppiata: valori esatti dei centri sugli assi h,k

Contesto C793/C801 (ultimo residuo della firma). Normalizza tutte cinque g_i(P)=1 e scrivi μ_i=g_i(Q), che per le tre P-only è zero e per le due Q-active nonzero. Indica α_i=a_i(h),β_i=b_i(k) (qui distinti da α comune del raw). Allora
```
α_i≠0 ⇒ c g_i(h) = α+1+α μ_i
β_i≠0 ⇒ d g_i(k) = α+1+α μ_i.
```

Infatti, da T(h,h,r)=0 per r∈R0, i coefficienti α_i g_i(h) delle tre b_i|R0 devono stare nell'unica relazione α_P (raw Q annulla R0; le due Q-active b_i annullano R0). Quindi g_i(h)=λ_h costante sugli α=P-only nonzero, se esistono. La polarizzazione binaria Q su h,h dà
`R_h=(α d/c²)q−((α+1)/c)k*`, q=h*−cv. Sostituzione diretta dalle forme f=c k*+αv,g=d h*+αv,binarie con v(h)=1/c e d c=−(2α+1); la parte rimanente di v si cancella per α²+α+1/3=0. Inoltre S_P(h,·)=k*, S_Q(h,·)=−(d/c)q.

Se α_P è nonzero, valuta T(h,h,z)=0 su ker B_Q e usa S_P(h,·): segue λ_h=(α+1)/c perché k* non appartiene a B_Q=span(x*,q), essendo v_R≠0 e x*,h*,k* indipendenti. Se α_P fosse zero, S_P(h,·)=k* sarebbe invece in B_Q, impossibile. Infine sottrai λ_h S_P(h,·) e usa l'indipendenza delle due b_Q per ricavare `g_i(h)-λ_h=(α/c) μ_i` sul supporto α_Q. Duale letterale per k. Non si può porre μ_i=1 nella stessa normalizzazione in cui g_i(P)=1.

Le due equazioni di ordine con un h/k e due ingressi R0 diventano
`Σ α_i b_i(r) g_i(s)+Σ g_i(h) a_i(r)b_i(s)=0`,
`Σ β_i a_i(s) g_i(r)+Σ g_i(k) a_i(r)b_i(s)=0` (solo i tre slot P), con g_i(h),g_i(k) ormai noti sui rispettivi supporti. In particolare i supporti P-only α,β sono entrambi nonvuoti. Questi sono vincoli esatti, non ancora esclusione.
