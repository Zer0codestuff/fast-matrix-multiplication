# C837 · W4/J1 con un solo radicale ambiente: esclusa la maschera piena sul puro f

Contesto C835/C836. V=R+X, x₀ pura f, \(\alpha_i=a_i(x_0)\), \(\gamma_i=g_i(x_0)\). Supponi tutti e tre gli α nonzero. Allora C835 dà tutti γ=0, e l'identità di C836 con le b indipendenti su V forza
\[
g_1=g_2=g_3=g\quad\text{su V}.
\]

Scrivi \(G(z)=\operatorname{tr}(z_R^2)\), quadratica fisica su V, e \(h(z)=H_P(z,z)\), quadratica raw. Il cubico fisico su V è identicamente zero; le due Q-active non contribuiscono perché le loro a annullano V. Dai tre centri uguali e dalla slice P vale dunque, come identità polinomiale:
\[
 F_{\rm raw}+3g(G-h)=0 .
\]
Se g|V nonzero, ne segue che G **discende al quoziente raw**: \(F_{\rm raw},g,h\) sono polinomi in \(M(V)^*\). Equivalentemente per ogni d∈ker M|V applica la derivata \(\partial_d\): \(g\,\partial_d G=0\) implica \(\partial_d G=0\). Ma dim V=5 e dim M(D)=4, quindi c'è un d nonzero in ker M|V; la sua componente R è nonzero perché M|X iniettiva. Pertanto \(\partial_d G\) è nonzero per nondegenerazione del pairing di traccia su R, assurdo.

Resta g|V=0, quindi tutti i g_i su V sono zero. Il forward \(T(r,x_0,y)=y r x_0\), r∈R,y∈Y, è allora identicamente zero: dei raw potrebbe apparire solo \(f(x_0)v(y)g(r)\); le Q-active muoiono nel verso positivo; le P-only non contribuiscono in nessuna rotazione perché g_i(r)=g_i(x₀)=b_i(x₀)=0. Contraddizione.

**Conclusione:** in questa carta, il puro-f x₀ deve avere supporto esattamente **1 o 2** nelle tre a ordinarie, non 0 (C836) e non 3 (qui). Il certificato usa solo un kernel V raw con parte interna e le tre centrali legate, nessuna ricerca numerica.

Nota di continuazione, nel supporto due con Γ₃=g₃(x₀)=0: le due centrali attive coincidono con g e g|V≠0 dalla frontiera positiva. Il termine aggiunto al vincolo di discesa è \(a_3 b_3(g_3-g)\). Su qualsiasi direzione nonzero d raw spenta in V, il confronto dei gradi in d implica che almeno uno fra \(a_3,b_3,g_3-g\) è proporzionale a g (se il prodotto è zero, la contraddizione di discesa è già completa). Infatti tre coefficienti direzionali nonzero contraddicono il coefficiente cubico; due coefficienti nonzero impongono che il terzo fattore coincida a scala con g dal coefficiente quadratico, mentre con uno solo il coefficiente lineare dà il prodotto di due fattori uguale a multiplo di \(g\,\operatorname{tr}(d_R\,\cdot)\). Non è ancora chiusura del supporto due.
