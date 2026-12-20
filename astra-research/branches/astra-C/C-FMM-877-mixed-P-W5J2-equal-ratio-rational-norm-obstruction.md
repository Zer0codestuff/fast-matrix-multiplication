# C877 · J2 non grafico scalar: ostruzione di norma razionale, e il Gram reale da solo non basta

Caso generico di C875: \(d_1=d_2=d\), fase relativa 0 o 2, Gram kl indipendente, due parametri cubici non eccezionali. Entrambi i segni devono essere + e n,m≠−3. Chiamo \(\beta=G(k_R,l_R)\), \(A\) il coefficiente quadratico negativo di \(\rho\) e \(X=c-c_{\rm vertice}\) come C875. Si ha
\[
  \rho=M(n)+A X^2=1/G(v_R^\#,v_R^\#)>0,\qquad
  M(n)=\frac{(n+3)^2(n^2+3)}{18(n+1)^2}.
\]

## Vincolo aritmetico sul rapporto

Sopra Q i tre vettori indipendenti \(k_R,l_R,v_R^\#\) sono effettivamente razionali: le fasi Fourier sono razionali in U,T (δ estratta dalle gambe), i due h sono rette uniche definite da vincoli lineari razionali, e le scale di C873 non richiedono radici. Il form \(G=\operatorname{tr}(rr')\) sullo spazio razionale sl₂ ha determinante −2 in base (diag(1,−1),E₁₂,E₂₁). Per congruenza il determinante nella base nuova è −2 per un quadrato razionale nonzero. Ma il Gram a blocchi ha determinante \((36-\beta^2)/\rho\) per ortogonalità C874. Quindi
\[
       \frac{\beta^2-36}{2\rho}\in(\mathbb Q^\times)^2.
\]
Le due formule esplicite di β e A danno rispettivamente
\[
 \frac{\beta^2-36}{2(-A)}
   =3\left(\frac{d-2}{d+1}\right)^2\quad(\tau=0),\qquad
 \frac{\beta^2-36}{2(-A)}
   =3\left(\frac{1-2d}{d(d+1)}\right)^2\quad(\tau=2).
\]
Ne segue \(\rho/(-A)=3Y^2\) per un razionale Y nonzero, quindi \(M(n)/(-A)=X^2+3Y^2\). Il fattore \(n^2+3\) in M(n) è già una norma in \(\mathbb Q(\sqrt{-3})\) nonzero. Dividendo le norme e i fattori quadrati si ottiene:
\[
 \boxed{\quad (d-2)/d\in N_{\mathbb Q(\sqrt{-3})/\mathbb Q}(\mathbb Q(\sqrt{-3})^\times) \quad(\tau=0), \qquad
 (1-2d)\in N(\mathbb Q(\sqrt{-3})^\times) \quad(\tau=2).\quad}
\]
Per esempio, la fase0 con d=−2 o d=4 è impossibile su Q per la valutazione dispari al primo inerte 2. Questa restrizione è necessaria, non sufficiente; non esclude tutti i d razionali ammessi prima.

## Controprofilo per le sole equazioni di Gram sopra R

Per fase0, d=−7/2, n=m=−2 e segni +, lo script fmm_C877_exact_gram_pilot.py verifica un punto algebrico esatto con \(\rho=\sigma=\eta=(38+3\sqrt{231})/252>0\). Ha quindi cubiche di kernel e tutti i Gram interni scalar indicati C874–C875 compatibili come dati reali. Questo **non** è un tensore o una decomposizione di rank22; indica che un'esclusione reale non può seguire da queste sole tre equazioni di Gram e dai due cubici. Per il punto specifico, il nuovo requisito razionale sulla fase0 è \((d-2)/d=11/7\), non una norma (11 inerte, esponente dispari). È un buon controllo per una vera fase successiva di verifica di tensore o di aritmetica.
