# C866 · W5/J0 non grafico completamente escluso: slice v=0 e inversa di rango massimo

Contesto e convenzioni C825,C833,C860: W5, assi raw alari iniettivi, intersezione esattamente una retta; f e g puri su x₀∈X, y₀∈Y. Sul sottospazio E=X+Y le forme centrate u,w,v sono tutte multiple della stessa χ, che vede entrambe le ali. J0 ⇒ rango S_P=3. La slice è
\[
 S_P=\beta_P-H,\quad \beta_P(z,z')=G(z_R,z'_R)+z'_Yz_X,\quad
 H|_{V\times V}=2\omega\,u\otimes w+2\omega^2\,w\otimes u,\quad V=\ker v.
\]
M(D) è tutto il raw 5D, quindi u,w sono indipendenti su V e H|V ha rango esattamente 2. Questa indipendenza vale anche dopo passaggio alle due coordinate Fourier reali, ma sotto è lecito usare ℂ.

## v non vede le ali (argomento reale)

Allora \(V=R_0+X+Y\), \(R_0=\ker v|R\) piano. C865 prova che \(K\cap\ker v\) ha quadratica fisica strettamente negativa, e pertanto \(R_0\) contiene una direzione strettamente negativa. In firma reale (2,1) ciò rende \(G|R_0\) nondegenere. Vale allora \(r_\beta=4\) su V (rango 2 interno più 2 forward). I due spazi riga/colonna di H sono entrambi \(\langle u,w\rangle\); l'intersezione con lo spazio riga di \(\beta_P|V\) (che annulla X) ha dimensione 1, perché la proiezione \(\langle u,w\rangle\to X^*\) ha esattamente rango 1; analogo per la colonna e Y. Ne segue
\[
 \operatorname{rank}(\beta_P-H)|_V\ \ge 4+2-1-1=4.
\]
Qui si usa la disuguaglianza elementare rank(A+B)≥rankA+rankB−dim(rowA∩rowB)−dim(colA∩colB): impilare i due operatori e poi applicare la somma perde al più dim(colA∩colB). Contraddizione con rank S_P=3.

## v vede le ali (argomento complesso)

Su V la riga e la colonna di β_P hanno precisamente i radicali destri \(X\cap V=\mathbf Cx_0\) e sinistri \(Y\cap V=\mathbf Cy_0\): poiché v nonzero su entrambe le ali, ciascuna delle due proiezioni \(V\to D/X,D/Y\) è suriettiva, e β_P sui due complementi è l'accoppiamento perfetto di dimensione 5. H annulla gli stessi assi perché x₀,y₀ hanno raw puro f,g. Passo quindi ai quozienti distinti destra/sinistra e scrivo \(B\) il pairing fisico invertibile 5×5, \(H=U_A C U_B^t\) con \(C=\begin{pmatrix}0&2\omega\\2\omega^2&0\end{pmatrix}\), dove le colonne di \(U_A,U_B\) sono u,w sui due quozienti.

Se \(B-H\) ha rango≤3, allora \(B^{-1}H\) ha coppia di autovettori indipendenti con autovalore 1; dato rank H=2, questo equivale alla proiettività di \(B^{-1}H\). Dunque
\[
             U_B^t B^{-1}U_A=C^{-1}.
\]
Ma \(\widehat u=u-(u_1/v_1)v,\ \widehat w=w-(w_1/v_1)v\) sono puramente interne e rappresentano le stesse forme su V. L'inversa fisica si calcola per tali covettori mediante \(G^{-1}\): per rappresentare sul lato destro la forma \(h\) su V, prendi \(r=G^{-1}h\) e aggiungi x∈X affinché \(v(r+x)=0\); x è in radicale destro fisico, quindi \(\beta_P(\cdot,r+x)=h\). Valutando \(\widehat u,\widehat w\) su r+x non interviene x. Ne segue che \(U_B^t B^{-1}U_A\) è simmetrica. L'inversa di C non lo è perché \(\omega\ne\omega^2\). Contraddizione. Non si presume che \(\widehat u,\widehat w\) siano reali in questo passo.

**Conclusione:** tutto W5/J0 non grafico escluso su R/Q (v attivo addirittura su ℂ). Insieme a C859 ciò chiude **tutto W5/J0 sopra R/Q**. Restano W5/J1 con blocco interno singolare e W5/J2; non è una chiusura del rank22 globale.
