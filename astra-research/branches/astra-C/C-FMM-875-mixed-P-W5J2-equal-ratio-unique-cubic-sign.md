# C875 · J2 non grafico a rapporto uguale: una sola branca di segno per ciascun cubico

Contesto C873/C874, rapporto d scalar, fasi relative 0 o 2, Gram kl indipendente (fuori d=2 o d=1/2 nei rispettivi casi). Le carte cubiche qui sono generiche nel senso di C873: i due parametri ν non sono 0,3 (−1 impossibile). Non si assumono invece valori generici per d o per il restante parametro lineare di ciascuna cubica oltre ai precedenti esclusi.

Pongo \(c=T(r)\), \(e=T(s)\) nei rispettivi frame, \(n=\nu_K,m=\nu_L\). Le espressioni C872/C873 danno direttamente R=G(r,r), S=G(s,s), J=G(r,s) e le quattro coordinate fisiche relative a k_R,l_R. Per chiarire la ricostruzione: \(G(r,r)=f(r)+g(r)+1/2-2U(r)^2-6T(r)^2\); analogamente per s. Se \(h_K=\gamma_K^t m+nv,\ h_L=\gamma_L^t m+mv\) (qui le m scalare/vettore si distinguono dal contesto), allora
\[
 G(r,k_R)=n+m(r)^t\gamma_K,\quad G(r,l_R)=m+m(r)^t\gamma_L,\quad
 G(s,k_R)=n+\gamma_K^t m(s),\quad G(s,l_R)=m+\gamma_L^t m(s).
\]
Il conto è dall'accoppiamento inverso con q,p puramente interni; nessuna correzione esterna.

Pongo \(\rho=G(r,r)-r_\times I^{-1}r_\times^t\) e \(\sigma=G(s,s)-s_\times I^{-1}s_\times^t\) con I del C874. Dunque da C874 devono essere entrambe strettamente positive. Lo script fmm_C875_equal_ratio_gram_scout.py scrive le due equazioni di compatibilità; fmm_C875_equal_ratio_quad_max.py completa esattamente il quadrato in c o e. I coefficienti quadratici sono
\[
 A_0=-18d/(d-2),\qquad A_2=18d^2/(2d-1).
\]
Sono negativi su ogni intervallo reale ancora ammesso da C874 (d<0 o d>2 in fase0; d<1/2, d≠0,−1 in fase2). Il massimo di \(\rho\) su c reale è **zero** col segno − nella formula per \(\mathfrak f/\nu\) di C873, oppure
\[
      (n+3)^2(n^2+3)/(18(n+1)^2)
\]
col segno +. Per \(\sigma\) la formula è identica sostituendo m a n, nel suo frame e con la convenzione di segno di C873. Il calcolo non dipende dal segno al lato opposto (ρ non usa i raw del cubico L, e viceversa). Le identità sono verificate simbolicamente nel log omonimo.

**Conclusione:** in qualunque ramo scalar qui coperto, entrambi i cubici devono usare precisamente il segno + e n,m non possono essere −3. Restano le due equazioni residue di Gram, i valori eccezionali dei ν, e le due frontiere del rapporto. È un'esclusione dei segni, non una chiusura del formato né del rank22.
