# C828 · Misto P grande: escluso interamente il supporto unilaterale b di rango ≤1 in raw4

Contesto C825/C827. Scrivi \(V=R+X,\ U=M(V)\), \(M\) le cinque coordinate raw, e \(B=\operatorname{span}(b_i|V)\) per le tre ordinarie veramente P-only. **Se \(\dim U=4\), allora \(\dim B\ge2\)**, senza assumere asse spento. Duale su R+Y. Tutti gli slot Q-active hanno a pura Y e b pura X, quindi scompaiono sui tripli V³, ma non li si assume Q-only.

## Da un iperpiano senza ordinarie alla sola forma esterna f

Supponi \(\dim B\le 1\) e prendi \(S=\operatorname{ann}(B)\subset V\). Su S la cubica raw è zero, \(H_P|S^2\) è il Gram fisico simmetrico e \(\dim M(S)\ge 3\). Se \(v|S\ne0\), il puro argomento cubica+skew di C825 (non richiede iniettività del raw) forza tutte le cinque forme raw nello span di \(u,v\) su S, assurdo. Quindi \(v|S=0,\ w|S=\lambda u|S,\lambda^3=-1\); \(u|S\ne0\) perché se no restano solo f,g. Questo mostra \(\dim M(S)=3\) ed esclude già B=0.

Poiché \(S\) ha dimensione4, \(S\to R\) ha rango almeno2. Sul margine \(V\times S\), le ordinarie si annullano perché tutte b P-only annullano S. Quindi le colonne \(H_P(\cdot,S)|V\) hanno il rango fisico \(\operatorname{rank}(S\to R)\ge2\); ma sono nello span dei due covettori \(2\omega\lambda u+2\omega^2 w\) e v ristretti a V. Questi sono dunque indipendenti, \(v|V\ne0\), e il rango è esattamente2. Segue \(X\subset S\) e \(B=\mathbf C(v|V)\). Per \(x\in X\) il medesimo margine fisico è zero, dunque \(u(x)=g(x)=0\) e \(w(x)=v(x)=0\). Le raw su X hanno quindi solo la coordinata **f**.

## Cancellazione esatta sulla frontiera Mat₂

Poni \(b_i|V=d_i v|V\). Per ogni x∈X il bilineare fisico \(T(x,z,z')\) è zero su V×V. Poiché il solo raw visibile in x è f, ne segue
\[
v\otimes \left(f(x) g+\sum_i d_i a_i(x) g_i\right)
+\left(\sum_i d_i g_i(x) a_i\right)\otimes v=0
\quad\text{su }V^2.
\]
Il secondo vettore è in A=span delle tre \(a_i|V\). Vale \(v\notin A\): altrimenti tutte le b P-only annullerebbero K, escluso da C827 per dim U=4. Proiettando dunque la prima gamba modulo \(\mathbf C v\), il secondo vettore è zero, e le tre a indipendenti danno \(d_i g_i(x)=0\) individualmente. Il primo vettore è a sua volta zero: \(\sum d_i a_i(x)g_i=-f(x)g\) su V.

Ora per r∈R,x∈X,y∈Y, l'unica rotazione raw è \(f(x)v(y)g(r)\); le Q-active sono nulle in ogni rotazione (a,b annullano R, a annulla X e b annulla Y). Per le P-only la rotazione con \(b_i(x)\) è nulla, così come quella con \(g_i(x)b_i(r)\). Di conseguenza
\[
y r x=\sum_i g_i(r)\,a_i(x)\left[b_i(y)-d_i v(y)\right].
\]
Lo stesso span delle tre dyadi contiene l'identità: dalla slice P, \(y x = \sum_i a_i(x)b_i(y)+f(x)v(y)\), e dalla slice P su X×V, \(f(x)=-\sum_i d_i a_i(x)\). Quindi coprirebbe I e tutto sl₂, spazio 4D contro ≤3. Contraddizione.

**Conseguenza:** con un asse x₀ raw spento e \(\dim M(V)=4\), C695 impone \(\dim B\le2\); qui otteniamo esattamente due e C827 impone \(\operatorname{rank} b_{\rm P}|K=1\). Resta il supporto di cardinalità due. Le equazioni lineari di C708 lasciano due carte: (I) i due cicli accoppiati collassano e rimane il solo terzo; (II) \(g_3(x_0)\ne0,\ g_1(x_0)=g_2(x_0)=0,\ a_3\parallel b_1\parallel b_2\) su V. Non si può importare direttamente l'esclusione di (II) di C708: con v=0 il nuovo modello raw può avere un iperpiano senza ordinarie a immagine 3D attraverso le due direzioni indipendenti f,g. Chiusure distinte in C829 e C830.
