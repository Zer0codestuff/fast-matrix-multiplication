# Revisione indipendente del nuovo upper B: tile SL₂(F₃), trasporto affine e residuo

Ambito chiesto: la versione reciproca senza cap-set (ledger RECIPROCAL-ORBIT-EXACT-REPLAY), non il nastro locale che verifica F, né il vecchio packing probabilistico. **Non ho trovato un errore in gruppo, trasporto o conteggio**. Verifica algebrica qui, replay indipendente in audit_B_reciprocal_orbit.py; non importa il codice B.

## Gruppo e copertura

In SL₂(F₃), prendo \(J=\left[\begin{smallmatrix}0&1\\2&0\end{smallmatrix}\right]\) e \(K=\left[\begin{smallmatrix}1&1\\1&2\end{smallmatrix}\right]\). Si ha \(J^2=K^2=-I,\ JK=-KJ\), dunque \(H=\{\pm I,\pm J,\pm K,\pm JK\}\) è un sottogruppo di ordine8. I sei elementi diversi da ±I sono le sei soluzioni di traccia0 e det1 (per ogni a, \(bc=-1-a^2\ne0\) lascia due coppie). Il gruppo ha 24 elementi: 8 prime colonne nonzero e 3 completamenti per det=1. Le matrici
\(M=\left[\begin{smallmatrix}0&1\\2&1\end{smallmatrix}\right]\),
\(N=\left[\begin{smallmatrix}1&0\\2&1\end{smallmatrix}\right]\)
non sono in H, e \(N^{-1}M=\left[\begin{smallmatrix}0&1\\2&2\end{smallmatrix}\right]\notin H\). Quindi le tre **coset sinistre** H,MH,NH sono distinte e partizionano tutte e 24 le matrici. In particolare i terzetti \((h,Mh,Nh)\) per h∈H sono disgiunti, senza assumere che M o N normalizzino H.

La SL₂(F₃) agisce per colonne sulle coppie di elementi di F_q indipendenti sopra F₃: stabilizzatore banale, perché due coordinate indipendenti permettono di leggere univocamente ciascuna riga di matrice. Ogni orbita ha perciò 24 elementi e la stessa partizione in otto path tiles. Su una copia \((C,A)=h p\), gli altri vertici sono \((A,A-C)\) e \((C,A-C)\); posto \(X=A-C\), sono tutti validi e distinti per l'indipendenza. L'inversione voce per voce è una biiezione sullo stesso dominio di coppie: l'esclusione è esattamente \(u,v\ne0,\ u\ne\pm v\), preservata da entrambi i reciproci. Non si presume che la scelta dei rappresentanti delle orbite sia equivariante sotto riscalatura.

## Trasporto fisico e conteggio

Pongo \(c=1/C,a=1/A,x=1/X\), da cui \((c-a)x=ca\). Per ogni intercetta b, il path usa retta foglia (a,b), primo punto (x,ax+b), retta centro \((c,z=b-ca)\) e punto remoto (a,b). Il punto primo è anche sulla retta centro dall'identità; il remoto giace sulla retta centro, ma non sulla foglia perché \(a^2+b\ne b\). Rette distinte e punti distinti derivano dall'indipendenza delle coppie, quindi nessuna degenerazione. Le tre incidenze reali hanno quozienti (a,x),(c,x),(c,a). Ogni fibra ha esattamente q elementi: nei secondi due casi l'intercetta è uniformemente z e \(b\mapsto z\) è una traslazione biiettiva. Pertanto la copertura su tutte le fibre si deduce dal quoziente, anche laddove il replay B decide di non scrivere un bit per ciascun output (q243).

Il dominio coperto ha (q−1)(q−3) coppie, dunque \(q(q-1)(q-3)\) output, in \(q(q-1)(q-3)/3\) path. Restano **esattamente \((4q-3)q\)** output. Le banche riutilizzabili sono al più q(q−1), una per endpoint ordinato foglia (a,b), remoto (a,b) come etichette delle due diverse famiglie matriciali; le etichette non implicano uguaglianza dei dati. Prestando il nastro di 5 prodotti per path + 2 per banca già auditato a parte, l'upper è
\[
  \frac53 q(q-1)(q-3)+2q(q-1)+2q(4q-3)
  =\frac{5q^3+10q^2}{3}-3q.
\]
Qui il primo termine sulla sinistra è cinque volte il numero dei path. Il benchmark precedente minus questo upper è \(q(q-1)(q-18)/6\), positivo per q=3^h≥27. Non è migliorativo ai due piccoli q=3,9; q=3 non ha orbite, e la formula è solo upper conservativo. Lo script indipendente riconta integralmente q=3,9,27: residui 27,297,2835, conteggi effettivi 54,1458,35154 e upper 66,1458,35154. Non ho eseguito lo script B che scrive automaticamente JSON nel suo ramo; il replay resta qui.

**Verdetto:** il delta deterministico SL₂/F₃ è consistente e non richiede cap-set. Il suo conteggio è per multiplication mascherata su incidenze, non per MM densa, e questo referto non certifica il nastro locale separatamente.
