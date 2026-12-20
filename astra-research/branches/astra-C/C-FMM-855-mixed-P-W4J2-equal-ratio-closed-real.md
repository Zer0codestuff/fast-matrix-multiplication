# C855 · W4/J2 a grafico e rapporti misti uguali: esclusione integrale su R e Q

Contesto C852–C854. In W4/J2 con kernel raw a grafico e \(d_1=d_2\), la slice fisica saturata forza per un piano M(K) reale un altro piano \(\mathscr T M(K)\) via cosquare. Per entrambi la cubica raw è zero, la bilineare H è simmetrica e il Gram è indefinito rango2 (C854, con isometria del cosquare). Inoltre v nonzero su M(K) per C849; su M(\mathscr T K) è ancora nonzero perché \(v'=e v,\ e\ne0\). **Le due condizioni di piano sono incompatibili** con e≠1 di C852. Qui si usa solo il primo kernel e la sua immagine, non il secondo.

## Parametri dei piani reali

Fase Fourier e scala come C849: su M(K) \(u=\gamma v+i h,\ w=\gamma v-i h\). Scrivi
\[
 f+g=\rho h+\theta v,\quad f-g=4\sqrt3\gamma h+\sigma v,\quad
 A=\rho/(2\sqrt3)+2\gamma,\quad B=\rho/(2\sqrt3)-2\gamma .
\]
Le componenti lungo h di f,g sono \(\sqrt3 A,\sqrt3 B\). C849 dà \(B=(A-1)/(3A+1)\), \(\gamma=(A-B)/4\). Se \(\gamma\ne1/4\), l'indefinitezza seleziona \(\theta=+2\gamma(2\gamma+1)\), \(\sigma=(2\gamma+1)\rho/(2\sqrt3)\), quindi \(f_v=(2\gamma+1)A/2,\ g_v=-(2\gamma+1)B/2\). Gli estremi \(\rho=0\) sono inclusi nella stessa formula quando il Gram è indefinito.

Per il trasformato, ruota di nuovo Fourier di una fase per usare \(u''=\omega u'=u+\omega^2\bar\lambda\,v/2,\ v'=e v\), dove \(g=\lambda u+\bar\lambda w+c v+e f,\ \lambda=x+i y\). Allora \(\gamma'=(\gamma+(-x-\sqrt3 y)/4)/e\), \(h'=h+\mu v,\ \mu=(y-\sqrt3 x)/4\). Da \(g'=f+[c+(1-e)/2]v\), il nuovo parametro \(B'=A\), dunque \(A'=(A+1)/(1-3A)\) e \(\gamma'=(A'-A)/4\). I denominatori sono obbligatamente nonzero: \(3A+1=0\) non soddisfa l'equazione su B e \(1-3A=0\) non soddisfa quella su \(A'\).

## Caso non eccezionale su entrambi i piani

Il Gram ha determinante \(-8\gamma(2\gamma+1)\), e il cambio (h,v)→(h',v') ha determinante e. Per isometria:
\[
 e=\pm \frac{(A+1)(3A-1)}{(A-1)(3A+1)}.
\]
Qui \(A=\pm1\) non sono possibili nei due piani indefiniti non eccezionali. Dalla relazione che definisce U sul piano iniziale e dal valore di \(\gamma'\) si leggono
\[
 y=-\sqrt3(B-eA)/2,\quad x=-4(e\gamma'-\gamma)-\sqrt3 y,\quad
 c=-(2\gamma+1)(B+e A)/2-2 x\gamma.
\]
Il coefficiente v' di g' sul piano trasformato deve valere \(-(2\gamma'+1)A/2\). Sostituendo, il residuo viene esattamente (sopra R, replay SymPy):
\[
\begin{array}{ll}
e\text{ con segno +}:&
-\dfrac{3(A+1)(A^2+1)(3A^2+1)}{2(A-1)(3A+1)^2},\\[4pt]
e\text{ con segno −}:&
+\dfrac{3(A+1)(3A^2-1)(3A^2+1)}{2(A-1)(3A+1)^2}.
\end{array}
\]
La prima riga non ha zero ammissibile. La seconda forza \(A=\pm1/\sqrt3\), per cui e=1, escluso da C852.

## Caso eccezionale

\(\gamma=1/4\) equivale ad A=0 o 1, e lo stesso vale per \(A'\). Dal trasporto \(B'=A\), l'unica coppia eccezionale che rimane con entrambi i Gram indefiniti è \(A=0,A'=1\): \(A=1\) darebbe \(A'=-1\) e rank1; \(A'=0\) darebbe \(A=-1\) e rank1. Allora f è identicamente zero sul piano iniziale (\(\rho=-\sqrt3,\sigma=-\theta\)), e g' è identicamente zero sul trasformato (\(\rho'=\sqrt3,\sigma'=\theta'\)). Dalla trasformazione di g' ottieni \(c=(e-1)/2\). Dalle equazioni precedenti lungo h e dal valore \(\gamma=\gamma'=1/4\) ottieni \(y=\sqrt3/2,\ x=-e-1/2\). Quindi \(\theta=c+x/2=-3/4\) e il Gram è rank1, contro C854. Contraddizione.

**Conclusione:** tutti i rapporti misti uguali, in W4/J2, sono ora esclusi sopra R/Q (non grafico da C851, grafico da qui). Restano W4/J2 grafico con rapporti distinti e W5. Nessun rank22 globale; nessuna affermazione sul complesso per questa nuova chiusura. Identità riproducibili in fmm_mixed_P_equal_ratio_real_cosquare.py e C-FMM-855-mixed-P-equal-ratio-real-cosquare.log.
