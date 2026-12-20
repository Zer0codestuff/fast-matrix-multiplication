# C862 · W5/J0 non grafico reale: v attivo in entrambi i kernel, blocco P interno singolare

Contesto C860/C861, intersezione raw alare di dimensione uno, \(M(X+Y)\) di dimensione3. Sulle ali u,w,v sono multipli della medesima coordinata effettiva χ. Qui ricavo due vincoli che non richiedono le maschere del grafico.

## v non può annullare un kernel

Se \(v|K=0\), C849 per una formula reale impone v pura Y*. Allora v annulla X; essendo \(v|X+Y=v_1\chi\) e χ|X nonzero, v₁=0 e v annulla anche Y, assurdo perché v pura Y* ma nonzero. Dualmente \(v|L\ne0\). In particolare, K e L non possono essere piani interni: se K⊂R, dall'identità H(K,Y)=β_P(K,Y)=0 e \(e_g\in M(Y)\) segue v|K=0; il duale su L. Dunque su R sia a sia b P-only hanno rango almeno2. Se inoltre \(v|X+Y=0\), nessun kernel Gram può essere rank1 (la sua retta pura X o Y sarebbe in ker v, dove il Gram reale è strettamente negativo; C853/C854). Quindi in quel sottocaso K,L sono reali indefiniti rango2.

## A=S_P|R² deve essere singolare: fatto generale non grafico

Il lemma Schur di C850, quando A è invertibile, non ha bisogno del grafico per la sua derivazione. Anche per J=0 o1, con D la matrice reverse dei J slot Q misti (D=0 se J0), il pairing raw corretto sulle ali è
\[
 H^\#_{EE}= H_{EE}+H_{ER} A^{-1}H_{RE}
           =\begin{pmatrix}0&I\\-D&0\end{pmatrix},\qquad E=X+Y .
\]
Questo pairing non deve essere invertibile se D è singolare, ma i **suoi due radicali hanno intersezione zero**: dalle due identità forward uno sta su X, l'altro su Y. Qualunque vettore in ker M|E starebbe in entrambi i radicali del membro sinistro. Quindi A invertibile impone il grafico per ogni J, non solo il grafico J2 usato in C850. Nel residuo non grafico **rank A≤2**. Questo non significa che le due famiglie ristrette R perdano necessariamente rango: con J0, se entrambe fossero basi su R, A sarebbe invertibile perché i tre coefficienti P-only sono nonzero. Quindi almeno una perde rango e, in questo ramo reale, esattamente a due. Su quel lato il comune kernel ordinario possiede una retta interna, utile per il prossimo momento misto.

Nessuna ulteriore esclusione di tutta la classe. Il caso v|E=0 e quello v|E≠0 ora si separano per la posizione reale dei due piani.
