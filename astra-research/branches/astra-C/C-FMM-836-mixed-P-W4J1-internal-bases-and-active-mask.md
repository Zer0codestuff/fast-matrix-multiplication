# C836 · W4/J1 con un solo radicale ambiente: basi interne e maschera attiva

Prosegue C835 nella medesima carta, con X raw radicale puro f, Y raw radicale non puramente g. V=R+X; \(a_i,b_i,g_i\) tre P-only, \(\alpha_i=a_i(x_0)\), \(\gamma_i=g_i(x_0)\), \(f_0=f(x_0)\ne0\).

1. Le tre \(b_i|R\) sono una base. Infatti le quattro righe \(b_i,\beta_4\) della slice P rimangono indipendenti su V: il nucleo della restrizione è pura Y* ed è zero per C835. Le b_i su X sono tutte multipli di \(\beta_4\), per cui qualsiasi relazione su R darebbe una dipendenza in quelle quattro righe su V. Dualmente le tre \(a_i|R\) sono una base. In particolare \(S_P|R^2\) ha rank3.
2. La maschera α non può essere vuota. Se lo fosse, \(S_P(x_0,V)=0=-f_0 v|V\), quindi v sarebbe zero su V. Tutti i tripli raw \((x_0,d,d')\) con \(d,d'\in V\) sono allora zero (x₀ puro f e v sul V zero); il fisico è zero e le Q-active muoiono su V³. Rimarrebbe \(\sum\gamma_i a_i\otimes b_i=0\) su V², che annulla tutti i γ_i grazie all'indipendenza e ai \(b_i|R\ne0\). Così il forward \(T(r,x_0,y)\) per r∈R sarebbe solo \(f_0 v(y)g(r)\), rank≤1 contro rango2 fisico. Anzi dalla riga \(v|R=-\sum \alpha_i b_i|R/f_0\) segue **v|R≠0** in tutta questa carta.
3. Tutte le γ_i sono zero sul supporto α (C835). Il triplo \(T(x_0,d,d')=0\) su V² dà esattamente
\[
  \sum_i \alpha_i b_i\otimes(g_i-g)+\sum_i\gamma_i a_i\otimes b_i=0.
\]
Perciò \(g_i-g\) per α attivi appartengono allo span delle \(b_j|V\) (proiezione nella seconda gamba, b indipendenti). Per i γ attivi, \(a_i|V\) appartiene allo span delle \(b_j|V\) con α attivi (proiezione nella prima gamba, b indipendenti). In particolare se α ha un solo posto, al più un γ è nonzero e uno deve esserlo: se tutti zero, l'unica centrale attiva coincide con g su R e il blocco positivo in x₀ avrebbe rango≤1. Se \(\alpha_1\) sola e \(\gamma_2\ne0\), a₂|V è multipla di b₁|V e \(g_1-g\) è multipla di b₂|V; la frontiera positiva mostra \(b_2|R\) esattamente normale isotropa del Borel che preserva x₀.
4. Se α ha supporto pieno, tutte γ si annullano. Per x₁∈X indipendente da x₀, il momento opposto \(T(x_1,x_0,z)\) su \(z\in V\), usando \(v|V=-\sum\alpha_i b_i|V/f_0\), dà \(\sum\alpha_i(g_i(x_1)-g(x_1))b_i|V=0\). Dunque **tutti i g_i-g annullano l'ala X**. Non si presume alcun analogo su Y senza un'analisi del radicale misto.

Queste sono condizioni necessarie, non ancora una chiusura del sottoinsieme W4/J1.
