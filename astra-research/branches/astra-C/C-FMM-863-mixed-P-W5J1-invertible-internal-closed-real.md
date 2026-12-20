# C863 · W5/J1: escluso su R/Q tutto il blocco interno P invertibile

Contesto W5, J=1, due ali iniettive, e **A=S_P|R² invertibile**. Questa ipotesi implica le tre basi a_i|R,b_i|R (la Q-active pura esterna non contribuisce su R²), più il grafico C862. Qui il guscio Schur di C850 trasferisce le chiusure di maschera W4 e W5/J0 senza pretendere che l'intero raw sia 4D.

## Almeno un asse puro Q-only

Rettifica H sull'ambiente raw 5D tramite \(H^\#=H+H P A^{-1}P^t H\), con P=M|R; rank4 e gli stessi radicali ambiente e_f destro, e_g sinistro. Infatti \(I+P A^{-1}P^t H\) è invertibile perché il complemento \(I+A^{-1}P^t H P=A^{-1}G_R\) è invertibile, e dualmente sul lato sinistro. Su E=X+Y questa rettifica è la matrice \([0,I;-D,0]\) di rango3, D una singola dyade Q reverse. M|E iniettiva per C862. Dunque il suo iperpiano **contiene almeno uno** dei due radicali ambiente: se evitasse entrambi, le due proiezioni sui quozienti 4D sarebbero isomorfismi e il pairing ristretto rank4. Se e_f è presente, è la retta destra del pairing rettificato, quindi **x₀ pura f sull'asse fisico Q-only** \(x_0\in\ker\beta_4\). Se è presente soltanto e_g, dualizza.

**Punto cruciale:** \(M(X)\) non può contenere e_g. Se e_g appartiene a M(E), è necessariamente il radicale sinistro della rettifica ristretto, situato nell'altra ala Y; poiché M(E) è iniettiva, non può stare anche in X. Se è fuori M(E), a fortiori. Quindi arrivare a M(X)=span(e_f,e_g) è sempre impossibile, pur avendo e_g disponibile nell'ambiente pieno.

## Identità di maschera riusabili

La forma Q-only \(\alpha_5\) non è nello span delle b P-only perché queste formano una base su R; inoltre nessuna loro combinazione è pura Y*. Il puro f x₀ annulla tutte le b P-only perché H(.,x₀)=0 e la slice P ordinaria è indipendente (anche se il Q misto attivo, \(\beta_4(x_0)=0\)). Quindi C835–C838 si applicano senza usare il numero di dimensioni raw: g₅(x₀)=0, supporto α di a_i(x₀) di cardinalità uno o due, unico γ a un posto diverso, sua normale b_j|R è il Borel di x₀ e g|R ne è l'autovalore. In particolare \(g_i-g=-(\gamma c_i/\alpha_i)b_j\) sui posti attivi, \(a_j=\sum c_i b_i\), su V=R+X.

## Maschera uno

Si trasferiscono integralmente i passaggi W5 di C858 sul sollevamento **puro g** \(d'=N_v+x\). In dettaglio, sul taglio v=0 solo l'ordinaria passiva sopravvive su V³: Gram rank3 impossibile per skew, e rank2 o Fourier dipendenti farebbero M(X)=span(e_f,e_g), appena vietato. La cubica binaria dà Gram rank1 e \(w=-\lambda u\) nel radicale del secondo Borel v, con g_passiva proporzionale alla direzione Fourier rimanente. Il nilpotente \(N_v\) dunque può essere sollevato con x∈X a una pura g. Su V, la sua riga S_P è soltanto b₁ e la sua colonna soltanto a_j; la frontiera al semisemplice h (eigen + su x₀) forza x∥x₀. Nel forward h,d',y le Q-active sono nulle per orientazione come in C858, anche la mista. E nel **margine in colonna su Y**, ora che \(x\parallel x_0\), il termine Q misto è comunque zero perché \(\beta_4(d')=\beta_4(x)=0\); il Q-only ha coefficiente P zero. Perciò \(b_j(d')a_j|Y=-g(d')v|Y\) e la stessa contraddizione C858 vale sia per Borel distinti sia coincidenti.

## Maschera due

Sia \(V_0=\ker(b_j|V)\). Identità raw \(F+3g(G-h)=0\) invariata. Se la normale b_j vede X, C859 (firma) esclude direttamente: V₀ proietta R pienamente e inietta come iperpiano raw 4D. Se b_j annulla X e M(V₀) è 4D, C858 esclude col confronto rank1. Se M(V₀) è 3D, C840 e C841 trasferiscono senza cambiare equazioni: l'argomento \(e_g\notin M(V_0)\) segue dalla formula H su quel piano, non dall'assenza nell'ambiente; e nel momento contrario \(T(x_1,x_0,z)\), il solo termine Q potenziale è \(\alpha_4\beta_4(x_1)g_4(x_0)\) perché il Q-only ha g₅(x₀)=0. I due assi Q separano ancora dalla forma \(\beta_P(x_0,\cdot)\) pura \(\alpha_5\) e danno la stessa contraddizione. Nessuna altra dimensione è possibile perché h_B è raw indipendente dall'ala X.

**Conclusione:** in W5/J1 su R/Q, il blocco interno A deve essere singolare, indipendentemente da quanto il kernel raw sia grafico; il risultato non afferma l'esclusione di W5/J1 singolare. Restano J0 non grafico, J1 singolare, J2. Nessun rank22 globale.
