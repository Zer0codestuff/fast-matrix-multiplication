# C874 · J2 non grafico, rapporti uguali: una fase impossibile e due intervalli separati

Contesto C872/C873. Divido il caso \(d_1=d_2=d\ne0,-1\). Uso il frame con \(m(k)=(0,1)\); la normalizzazione \(m(l)=(0,-1)\) vive nel frame dell'altra fase relativa \(\tau\in\{0,1,2\}\). La rotazione di fase sui covettori m è \(R=[[-1/2,-3/2],[1/2,-1/2]]\). Quindi nel primo frame
\[
 h_K=\gamma_K^t m+\nu_K v,\quad \gamma_K=(-6,-6)^t,\qquad
 h_L=\gamma_L^t m+\nu_L v,\quad \gamma_L=(R^\tau)^t(-6,6)^t.
\]
Le due parti R dei vettori k,l hanno entrambe norma −6. Con \(P=l_Y k_X\) e \(P_D=l_YD^{-1}k_X\) si ha
\[
 [h_K,h_L]=G(k_R,l_R)+P,\qquad
 [h_L,h_K]=G(k_R,l_R)-P_D.
\]
Dalla compressione centrata, le due quantità sono esattamente \((6,-12),(6,6),(-12,6)\) rispettivamente alle fasi 0,1,2; il conto è \(\gamma_K^t J_m\gamma_L,\gamma_L^t J_m\gamma_K\), e nella scala di C873 non dipende da alcuna cubica residua. Formalmente \(k_X=(h_K)_Y,\ l_Y=(h_L)_X\) per l'inverso fisico, confermando entrambi i segni.

## La fase 1 non può avere rapporti uguali

La fase 1 ha \(\gamma_L=-\gamma_K\), quindi \(h_K+h_L=(\nu_K+\nu_L)v\) con \(\nu_K+\nu_L\ne0\): all'esterno sono due covettori nonzero di supporti puri opposti. Inoltre \(P+P_D=0\). Con D=dI e d≠−1, ciò forza P=0 e \(G(k_R,l_R)=6\). In firma (2,1) due vettori di norma −6 con pairing +6 sono opposti (uguaglianza nel Cauchy inverso, o complemento positivo alla prima retta). Dunque \(k_R+l_R=0\). Ma \(v_R=G_R(k_R+l_R,\cdot)/(\nu_K+\nu_L)\) sarebbe zero, contro C872. In realtà la stessa esclusione vale per qualsiasi D nella fase 1 quando \(P=0\); un residuo con rapporti distinti richiede \(P_D=-P\ne0\).

## Le altre due fasi e il caso estremale

Per d scalar, \(P=(1+1/d)^{-1}([h_K,h_L]-[h_L,h_K])\). Ne seguono
\[
 G(k_R,l_R)=6(1-2d)/(d+1)\quad(\tau=0),\qquad
 G(k_R,l_R)=6(d-2)/(d+1)\quad(\tau=2).
\]
Il Cauchy inverso richiede valore assoluto almeno 6. Per \(\tau=0\) questo impone \(d\le0\) oppure \(d\ge2\); per \(\tau=2\) impone \(d\le1/2\). Quindi d positivo resta solo in \((0,1/2]\) (fase2) o [2,+∞) (fase0).

In tutte queste carte scalar, \(v_R^\#=G_R^{-1}v_R\) è ortogonale a k_R,l_R. Infatti C872 identifica \(v_X=\lambda y_d,v_Y=-\lambda x_d\), e \((h_K)_Y(y_d)=(h_L)_X(x_d)=0\) perché le due forme sono sull'iperpiano ann(d₀) con supporti puri. Allora anche \([v_E,(h_K)_E]=[v_E,(h_L)_E]=0\), e il pairing centrato completo vale zero per entrambi. Pertanto \(v_R^\#\ne0\) è spacelike, dato k_R timelike. Fuori dagli estremi di dipendenza (d=2 in fase0 e d=1/2 in fase2, oltre i valori 0 e −1 già vietati), il Gram \(I=G|_{\langle k_R,l_R\rangle}\) è invertibile e \(\langle k_R,l_R\rangle=(v_R^\#)^\perp\). Se \(r_\times=(G(r,k_R),G(r,l_R))\) e analogamente s, usando v(r)=v(s)=1 si ottiene
\[
 G(r,r)-r_\times I^{-1}r_\times^t=
 G(s,s)-s_\times I^{-1}s_\times^t=
 G(r,s)-r_\times I^{-1}s_\times^t
 =1/G(v_R^\#,v_R^\#)>0.
\]
Sono due equazioni di compatibilità e una disuguaglianza in dati espliciti C872/C873 (oltre alla condizione sul d). Non si rivendica che bastino per il tensore o che tutte le carte residue siano vuote.
