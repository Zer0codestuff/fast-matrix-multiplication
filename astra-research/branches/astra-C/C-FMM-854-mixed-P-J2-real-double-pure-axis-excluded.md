# C854 · J2/W4 grafico reale: vietata una retta pura X che annulla entrambe le gambe P

Contesto C833/C850, J2/W4 con kernel raw a grafico, sopra R. Le tre famiglie P-only sono basi su R e II raw H è nondegenere; U è l'iperpiano \(g=a u+b w+c v+e f\), e≠0. Dimostro: **non esiste x∈X nonzero in K che annulli tutte le b P-only**. Dualmente non esiste y∈Y∩L che annulli tutte le a P-only. In particolare, nella carta dei due rapporti uguali di C852, **entrambi i Gram di K,L devono avere rango2 indefinito**, non solo almeno uno (migliora C853).

## Tre covarianti esterne e la retta critica

Supponi x come sopra. Se v(x)=0, F(x)=H_P(x,x)=0 implicano u(x)=w(x)=0; dalla riga \(H_P(x,\cdot)=\beta_P(x,\cdot)\ne0\) ottieni v pura Y*. Quindi v|K=0 e C849 forza una b P-only pura Y*, impossibile nel grafico con margine saturo. Dunque scala x a v(x)=1.

La raw \(H_P(x,\cdot)=\beta_P(x,\cdot)\) è pura Y*. Anche \(H_P(\cdot,x)\) è pura Y*, perché il vero pairing ha x nel radicale destro, le b P-only muoiono su x, e i Q-active sono reverse puri. Infine il covettore raw \(Q_{Mx}\) è puro Y* sul fisico: \(T(x,x,\cdot)=0\), le P-only muoiono tutte su entrambe le gambe x, e la parte Q rimane nella famiglia a_Q, pura Y*. Quindi tutte tre covarianti annullano M(V), V=R+X. Ma dim M(V)≥3: se 2, M(K)=M(X)=M(V), qui H è identicamente zero per H(K,X)=0 e la cubica è zero; con v nonzero C824 forza tutte le cinque forme proporzionali su questo piano, assurdo. Dunque le tre covarianti sono proporzionali; H(x,.) e H(.,x) sono nonzero per i margini iniettivi.

In particolare \(Mx\) è autovettore del cosquare, con autovalore e perché v(x)=1 e \(v'=e v\) (calcolo C852, formula raw indipendente dai rapporti fisici). Da \(u'=e u,w'=e w\) si ricavano \(a=2(\omega e-\omega^2)w,\ b=2(\omega^2e-\omega)u\), valutati in x. Scrivo da qui u,w,f,g per i valori in x. Il rapporto \(Q_x/H(x,\cdot)\) su U è \(f+g/e\), confrontando i coefficienti lungo la coordinata libera f. I coefficienti lungo u,w danno
\[
 2u^2+w(1-2\omega^2 f-2\omega g)=0,\qquad
 2w^2+u(1-2\omega f-2\omega^2 g)=0.
\]

## La realtà forza un punto raw esplicito, poi il rango cade

Se u=w=0, H_diag=F=0 chiedono f+g=−1/2, fg=1/12, discriminante <0. Altrimenti, poiché u,w coniugate, ponendo \(A=uw>0,\ p=f+g=2A-1/2,\ q=f-g\), il prodotto delle due equazioni dà
\(4A=(1+p)^2+3q^2\), ossia \(3q^2=-4(A-1/4)^2\).
Quindi \(A=1/4,\ p=q=0\), f=g=0. Dalla cubica \(u^3+w^3=-1/4\) e |u|=1/2, dopo fase si ha u=w=−1/2. Dalle equazioni precedenti e dall'autovalore seguono \(c=-(1-e)/2,\ a=\omega^2-e\omega,\ b=\omega-e\omega^2\). Con \(L_1=\omega u+\omega^2 w-v/2\), \(L_2=\omega^2u+\omega w-v/2\), ora come **forme** su U, questo significa
\[
 g-L_2=e(f-L_1).
\]
L'unico fattore tripla nonzero in x è \(L_0=u+w-v/2=-3/2\), quindi la slice raw intera in x è
\[
 T_{\rm raw}(x,\cdot,\cdot)= -L_2\otimes L_1+g\otimes f
   =e(f-L_1)\otimes f+L_2\otimes(f-L_1).
\]
La forma \(f-L_1\) è pura Y* perché \(H_P(x,\cdot)=g-L_2=e(f-L_1)\) è la riga fisica. Pertanto la raw sulla slice x è zero su V². Lì la fisica è anche zero, le Q-active muoiono (a_Q|V=0), e per le P-only resta solo \(\sum g_i(x) a_i\otimes b_i\), che annulla tutti i g_i(x) perché le due famiglie sono indipendenti già su R. Nella frontiera positiva \(T(r,x,y)\), r∈R,y∈Y, adesso non appare alcuna ordinaria (a,b,g di x tutti zero nei P; Q muoiono per orientamento). Il raw, nel verso \((x,y,r)\), è soltanto \(e(f-L_1)(y) f(r)\), rank≤1 contro rango2 fisico. Contraddizione.

**Applicazione ai rapporti uguali:** se il Gram di K fosse rank1, sopra R la sua proiezione a R sarebbe una retta, e ci sarebbe x puro nonzero in K. La coniugazione saturata di C852 manda x in \(-x/d\in\widehat L\), per cui annulla tutte le b P-only, appena escluso. Dualmente L. Per rapporti distinti il lemma vale ugualmente ma non implica a priori l'annullamento delle b su una retta pura K.
