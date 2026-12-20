# C867 · Sottrarre subito le dyadi Q: asse obbligato J1 e compressione inversa esatta J2

Contesto C825/C833, W5. Indico con \(F_Q\) la somma delle J dyadi Q-attive pesate nella slice P e con \(S_0\) la parte delle sole tre ordinarie P-only. Allora
\[
  B=\beta_P-F_Q=
  \begin{pmatrix}G_R&0&0\\0&0&I\\0&-D&0\end{pmatrix},\qquad S_0=B-H,\quad \operatorname{rank}S_0=3 .
\]
I blocchi sono R,X,Y; i due assi Q sono scelti biortogonali, \(D=\operatorname{diag}(d_1,d_2)\). Nessun complemento di Schur interno o ipotesi di grafico. Rispetto alle due famiglie raw \(U_A=(u,w,v,f), U_B=(u,w,v,g)\) indipendenti, \(H=U_A C U_B^t\) e
\[
 C=\begin{pmatrix}0&2\omega&0&0\\2\omega^2&0&0&0\\0&0&1/2&1\\0&0&1&0\end{pmatrix},\qquad
 C^{-1}_{v,f/g}=\begin{pmatrix}0&1\\1&-1/2\end{pmatrix}.
\]

## J1 (anche con blocco interno singolare)

B ha rango6. Applicando il limite di intersezione alla differenza B−H, le dimensioni delle intersezioni riga e colonna devono sommare almeno 7. Dato che ciascuna è al massimo4, almeno una vale esattamente4. La radicale destra di B è l'asse X non coperto dalla dyade Q mista, la sinistra l'asse Y omologo. L'inclusione su riga risolve \(H(D,x_{\rm Q-only})=0\), cioè \(M(x_{\rm Q-only})\parallel e_f\); su colonna, \(M(y_{\rm Q-only})\parallel e_g\). L'iniettività sulle ali rende tali vettori raw nonzero. Dunque **l'asse puro trovato via Schur in C863 persiste anche quando il blocco interno è singolare**, con nessuna revisione delle ipotesi di maschera: la base su R e le assenze di certi assi puri del resto di C863 non si trasferiscono automaticamente.

Se entrambi gli assi Q-only sono radicali raw corretti, si possono quozientare e B è invertibile 6×6. Allora
\[
       \operatorname{rank}\big(C^{-1}-U_B^t B^{-1} U_A\big)\le1 .
\]
Dimostrazione: la corrispondenza tra i kernel di \(B-U_A C U_B^t\) e di \(C^{-1}-U_B^t B^{-1}U_A\) si ottiene con \(z=B^{-1}U_A t\); l'iniezione di \(U_A\) rende questa una biiezione. Sotto rank3 su dim6 il secondo kernel ha dim3. Questa è una matrice 4×4 di **difetto uno**, non una condizione numerica approssimata.

## J2 (grafico o no, e qualsiasi rango interno)

B invertibile su D con dimensione7. La stessa identità di nullità dà ora
\[
                    U_B^t B^{-1} U_A=C^{-1}
\]
esatta, perché il kernel ha dimensione4. Inoltre i vettori colonna \(a_i\) delle P-only appartengono a \(\ker(U_B^t B^{-1})\), e le righe \(b_i^t\) annullano \(B^{-1}U_A\): il prodotto \(P=H B^{-1}\) è una proiezione lungo S₀ e \(S_0B^{-1}=I-P\); l'altra relazione si ottiene dualmente. Entrambi gli spazi delle P-only possono quindi essere ricostruiti dal raw e dalle due d_i, senza usare i coefficienti delle terze gambe. In particolare, per i kernel precedenti (vincolati anche dagli assi Q puri), si ottiene
\[
 K=B^{-t}\operatorname{im}U_B\cap(R+X),\qquad
 L=B^{-1}\operatorname{im}U_A\cap(R+Y).
\]

Dal blocco comune (u,w) si ottengono due esclusioni immediate.
- d₁=d₂=−1 rende B e B⁻¹ simmetrici, incompatibili con C⁻¹ nonsimmetrica su (u,w): escluso già su ℂ.
- d₁=d₂=+1 rende la parte simmetrica di B⁻¹ nulla sulle ali e pari a G_R⁻¹ su R: indice negativo al più1. Ma sul piano reale \((\Re u,\Im u)\) la parte simmetrica di \(C^{-1}\) è definita negativa, rango2. Escluso su R/Q. In coordinate \((\Re u,\Im u)\), la matrice H ha diagonale −2 e skew ±2√3, perciò l'inversa ha simmetrica −I/8. Non si presume che u,w individualmente siano covettori reali.

Queste esclusioni coprono W5 senza ipotesi interna, non l'intero J2. Le coppie di rapporti restanti e J1 singolare rimangono in corso.
