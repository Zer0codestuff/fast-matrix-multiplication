# C872 · J2 non grafico: il dark esterno è il duale simplettico di v e v_R è attiva

Contesto C867/C868. \(J=2,W=5\), D₀ non grafico, \(B=\beta_P-F_Q\) invertibile blocco \(G_R, [0,I;-D,0]\). Indico \([h,k]=h^tB^{-1}k\) per i covettori fisici. Le tre centrate u,w,v esterne identificano \(\operatorname{ann}(d_0)\subset E^*\), d₀ un generatore puramente esterno di D₀. Qui vale la compressione esatta C867, senza Schur interno.

## Skew esterno

La parte alternante \(A_E\) di B⁻¹ su E* è la somma dei due blocchi sulle coppie duali X_i*,Y_i*, ciascuno con coefficiente \(\kappa_i=(1+1/d_i)/2\) (segno − nel quadrante X×Y e + nel duale). Sullo spazio centrato esterno, questa alternante ha rank2 e radicale precisamente la retta di \(v_E=v|E\): la compressione centrata di C⁻¹ ha esattamente quella skew, e la parte interna di B⁻¹ è simmetrica. Segue:
- Se nessun d_i=−1, \(A_E\) invertibile e \(A_E v_E\parallel d_0\), con scalare nonzero. È il duale simplettico della retta dark.
- Se esattamente un d_i=−1, \(A_E\) ha rank2, la proiezione dell'iperpiano ann(d₀) sull'altra coppia è suriettiva (altrimenti la skew ristretta avrebbe rank0), quindi d₀ vede la coppia −1. In tal caso \(v_E\in\ker A_E\), concentrata sulla coppia −1. Entrambi −1 erano già esclusi.

Siccome tutti e cinque i raw esterni stanno nel sottospazio ann(d₀), la coppia con v è simmetrica anche per f,g: \([v,f]=[f,v]=[v,g]=[g,v]=1\). Scrivo
\[
 f=a^t m+c v+p,\qquad g=b^t m+e v+q,
 \quad m=(U,T)^t,\quad u=U+\delta T,\ w=U-\delta T,\quad\delta^2=-3 .
\]
I covettori p,q sono puramente R e indipendenti (C868); le coordinate U,T sono razionali se lo sono le gambe fisiche originarie reali. Con \(r=G_R^{-1}q\in K\cap R,\ s=G_R^{-1}p\in L\cap R\) (C867), si ha \(v(r)=v(s)=1\): infatti \([q,v]=1\), \([v,p]=1\), visto che v ha pairing zero sulle tre centrate. **Quindi \(v_R\ne0\)** nel J2 non grafico, oltre a v_E nonzero. Nessun bloccaggio supposto sul tipo reale di v_R.

## Due equazioni cubiche scalari su dati puramente esterni

Il blocco inverso in m è
\[
 J_m=\begin{pmatrix}-1/8&-1/8\\1/8&-1/24\end{pmatrix};
\]
segue invertendo \([[-2,6],[-6,-6]]\) dalla formula H di C825 con \(\delta^2=-3\). C867 dà precisamente
\[
 \begin{split}
 m(r)^t&=-b^tJ_m,& f(r)&=-1/2-e,&
 g(r)&=G(r,r)+e+b^t m(r),\\
 m(s)&=-J_m a,& g(s)&=-1/2-c,&
 f(s)&=G(s,s)+c+a^t m(s),\\
 G(r,s)&=[q,p]=-1/2-c-e+b^tJ_m a .
 \end{split}
\]
Per esempio \([g,m]=[m,f]=0\), \([g,v]=[v,f]=1\), \([g,f]=-1/2\) dalla compressione, poi si espandono p,q. Su r, s la cubica fisica è zero e le ordinarie si annullano perché rispettivamente r∈K,s∈L. Poiché v(r)=v(s)=1, per z=r,s:
\[
 3 f(z)g(z)=-4U(z)^3+36U(z)T(z)^2-3U(z)^2-9T(z)^2+1/4 .
\]
Se \(e\ne-1/2\) e \(c\ne-1/2\), queste determinano in forma razionale le due norme interne di r,s dai soli coefficienti esterni a,b,c,e. Nei casi eccezionali la stessa formula impone un polinomio negli a o b. Resta da imporre il resto dei due piani cubicamente nulli e il tensore, quindi questi non sono certificati di inesistenza. Riduzione nuova: Gram interno parziale + duale simplettico del dark, con nessuna base interna assunta.
