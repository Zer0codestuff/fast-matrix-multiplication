# C848 · W4/J1 integralmente esclusa sopra R (dunque sopra Q), residuo complesso delineato

Contesto C846/C847. Il caso con kernel raw a grafico è già escluso sopra ℂ. Nel caso non grafico, C847 impone sull'iperpiano raw \(w=-u\) e per il centro comune r \(u(r)=1,\ f(r)=g(r)=\pm1\). Queste normalizzazioni sono complesse; per una formula reale, tuttavia, K,L sono reali e la loro intersezione è una retta definita su R, per cui scegli \(r_{\mathbb R}\) reale nonzero. Le coordinate Fourier u,w sono coniugate sulle entrate reali (anche dopo la fase a radice cubica usata per ottenere w=−u), mentre f,g,v sono reali. Dunque \(u(r_{\mathbb R})\) è immaginario puro nonzero. La scala che impone u(r)=1 è \(1/u(r_{\mathbb R})\), e \(f(r)=f(r_{\mathbb R})/u(r_{\mathbb R})\) è immaginario puro, impossibile ±1. Quindi **nessun W4/J1 reale**, inclusa la carta non grafica.

La distinzione di campo è necessaria: sopra ℂ rimane il centro semisemplice del ramo C847. In quella carta, ponendo \(h=u+\varepsilon v/2\) interno, \(F_*=f+v/2,\ G_*=g+v/2\) sul piano h=0, si possono scegliere \(k\in K\setminus\mathbb C r,\ l\in L\setminus\mathbb C r\) con \(h(k)=h(l)=0\). Per il pickoff C847, k è nella Borel dell'asse +ε e la sua ala pura eigen +ε, l nella Borel duale e nella corrispondente ala. Dunque \(k^2=l^2=0\) dopo aver tolto il r semisemplice, e \(F(k)=H(k,k)=F(l)=H(l,l)=0\). Se v|X nonzero, v(k) deve essere nonzero (altrimenti la riga H(k,.) sarebbe un multiplo di v e dovrebbe annullare X, contro rango fisico individuale). In tal caso
\[
 F_*(k)+G_*(k)=0,\quad F_*(k)^2=-v(k)^2/12,\qquad
 G_*|X=-[F_*(k)/v(k)]\,v|X,
\]
e dualmente su Y con l. Sono vincoli per il complesso, non una chiusura. Restano comunque J=2 e W=5 nei tre campi; non lower bound globale rank22.
