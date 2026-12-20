# C850 · Due slot Q misti con kernel raw a grafico: lemma di Schur invertibile e firme

Contesto C834, due ali iniettive, J=2 (entrambi i Q-active sono P-attivi). Fisso basi X,Y di pairing duali nelle quali la parte Q mista di S_P è la matrice diagonale \(D=\operatorname{diag}(d_1,d_2)\) nel blocco reverse Y×X, \(d_i=g_i(P)/g_i(Q)\ne0\). È un nuovo lemma di rango per la carta J2, non usa C847.

## Rango interno

Se W=4 e il kernel raw è un grafico su R, le tre P-only hanno basi a_i|R,b_i|R. Infatti entrambe le proiezioni di S_P sulle ali reverse hanno rango2 (ci sono le due famiglie Q pure), e \(D_0\) di dim3 dà esattamente il sottospazio di righe di S_P che annullano X. Per il grafico, nessuna di queste righe può essere pura Y*: sarebbe \(\beta_P(d_0,\cdot)\) con d₀_R=0. Se una combinazione delle tre b P-only annullasse R, sottrai la sua componente X* usando le due b Q-active (entrambe presenti nello spazio riga di S_P); il resto è pura Y* nel sottospazio che annulla X, dunque zero. Contro l'indipendenza globale delle cinque b. Dualmente per le a.

Dunque \(A=S_P|R^2=G_R-H_{RR}\) è invertibile, con \(G_R\) la metrica fisica di traccia nondegenere. Questo è anche un punto di partenza autonomo per qualunque W se il blocco interno A è invertibile.

## Schur esterno

Su \(E=X+Y\), prendi il complemento di Schur di A in S_P. Le tre P-only sono di rango3 e saturano A, quindi il complemento residuo è **esattamente** il blocco reverse dei due Q misti. Dalle tre blocchi fisici si ricava
\[
 H^\#_{EE}:=H_{EE}+H_{ER} A^{-1}H_{RE}
   =\begin{pmatrix}0&I\\-D&0\end{pmatrix}.
\]
Il membro destro è invertibile rank4, mentre il sinistro fattorizza attraverso lo stesso pairing H, quindi **rank H=4** e **rank M|E=4**. In particolare per W4, M|E è iso sul raw e H raw è invertibile: l'iperpiano non contiene nessuno dei due radicali ambiente (C834). Questa conclusione elimina nel grafico anche l'intero sottocaso W4/J2 a rank H=3.

Per W4 identifica E con U usando M|E; sia P la matrice \(M|R\) in queste coordinate. Woodbury (oppure moltiplicazione diretta) dà
\[
 (H^\#)^{-1}
 = B^{-1}-P G_R^{-1}P^t,\qquad
(H^\#)^{-1}=\begin{pmatrix}0&-D^{-1}\\I&0\end{pmatrix},
\]
dove B è il pairing raw su U. Quindi la skew inversa è invariata. In particolare se entrambi \(d_i=-1\), l'inversa è simmetrica, B sarebbe simmetrico e U sarebbe un sottospazio isotropo 4D per Ω ambiente, impossibile sopra ℂ.

## Conseguenze reali

Per un reale, la parte simmetrica di B e della sua inversa sono congruenti. La simmetrica raw ambiente ha segnatura (1,3,1) (due Fourier negative, blocco p,v iperbolico e retta q=f−g di radicale); la restrizione a 4D ha almeno due negative. Il termine \(P G_R^{-1}P^t\) aggiunge al più una direzione negativa. La simmetrica di \((H^\#)^{-1}\) ha segnatura \((m,m,4-2m)\) con \(m=\#\{i:d_i\ne1\}\). Se entrambi \(d_i=1\), allora m=0, impossibile sopra R (due negative contro al più una). Se esattamente uno d_i=1, la restrizione simmetrica raw non può avere tre negative; quindi U deve contenere il radicale simmetrico q, ossia \(\ell_f=\ell_g\) per un'equazione \(\ell=0\) di U (altrimenti proietta isomorficamente sulla parte nondegenere (1,3)). 

Questi sono vincoli e due esclusioni di rapporto nel grafico, non l'intera J2. Il caso con kernel non grafico richiede un altro argomento. Per W5, il complemento H# resta rank4 se A invertibile, ma l'ultima inversione ambientale non si trasferisce senza proiettare radicali diversi.
