# C859 · Chiusura integrale W5/J0 a grafico su R/Q mediante firma del Gram

Contesto C858, W5,J0, kernel raw grafico (\(D_0\cap(X+Y)=0\)). C858 impone maschera di due posti sul puro f x₀, con \(\beta=b_3|V\) (normale del solo centro P visibile) che **non** annulla X. \(V_0=\ker\beta\) proietta quindi su tutto R, e la metrica fisica \(G(z)=\operatorname{tr}(z_R^2)\) su V₀ ha rango3 e segnatura nondegenere (2,1). Sul medesimo V₀ il cubico impone \(F+3g(G-h)=0\), g nonzero. Ogni direzione raw spenta sul V₀ dovrebbe annullare il Gram per derivazione; col grafico e la proiezione piena ciò è impossibile. Quindi \(M(V_0)=W_0\) è un iperpiano raw 4D.

Poiché F è divisibile per g su W₀ e il cubico binario lo è, almeno un fattore della tripla è multiplo \(k g\). Dopo fase coniugata scrivi \(L_0=u+w-v/2=k g\). k è **reale**: L₀ e g sono entrambi reali sul fisico, anche dopo fase. La relazione, nonzero nell'ambiente 5D, definisce W₀. Dalla cubica fisica,
\[
 G=-2uw+v^2/2+gv-\tfrac{2k}{3}L_1 L_2 .
\]
Prima di confrontare le firme ricordare che \(u,w\) sono *coniugate*: la coordinata \(t=u-w\) è immaginaria pura su vettori reali, non reale.

## k≠0

Sostituisci \(g=(u+w-v/2)/k\) e usa \(s=u+w,\ t=u-w,\ v\) coerenti con il quoziente per la direzione rad f. Poiché \(L_1L_2=u^2+w^2-uw+\tfrac12 v(u+w)+v^2/4\), la matrice di G è blocco \(t^2\) di coefficiente \((1-k)/2\), e blocco s,v
\[
 \begin{pmatrix}-(3+k)/6 &(1/k-k/3)/2\\
 (1/k-k/3)/2&-(k^2-3k+3)/(6k)\end{pmatrix}.
\]
Il secondo determinante è \((k-1)/(4k^2)\). Quindi in coordinate **complesse** s,t,v il determinante è \(-(k-1)^2/(8k^2)\). Ma in coordinate fisiche reali usa \(t_{\rm real}=\delta t,\ \delta^2=-3\), per cui il determinante diventa **\((k-1)^2/(24k^2)\ge0\)**. Per k=1 è rank<3, altrimenti ha segno opposto alla firma (2,1). Contraddizione.

## k=0

Ora s=v/2, \(G=t^2/2+3v^2/8+gv\) su coordinate indipendenti t,v,g, sempre modulo f. Sostituendo \(t=t_{\rm real}/\delta\), il primo pezzo è negativo e l'altro blocco iperbolico. La firma è (1,2), ancora opposta a (2,1). Contraddizione.

**Conclusione:** nessuna formula reale o razionale nel ramo W5/J0 a grafico. Restano W5/J0 con kernel non grafico, J1 e J2. Il segno di firma non dà un'esclusione complessa, e non si conclude rank22 globale.
