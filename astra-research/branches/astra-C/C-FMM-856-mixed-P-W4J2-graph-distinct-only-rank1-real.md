# C856 · W4/J2 grafico reale con rapporti distinti: entrambi i kernel devono essere rank1

Contesto residuo C855: W4/J2 a grafico, \(d_1\ne d_2\ne0\) (entrambi nonzero). Valgono basi P-only interne, H nondegenere e Schur C850. Il cosquare realizza ancora **interi piani cubicamente nulli**, non solo una retta per rapporto, ricombinando i due pivots. Questo consente di espellere tutti i Gram indefiniti reali.

## I due pivots forzano il piano intero

Per \(z_i=P-d_i Q\), il pairing fisico ha rank7 su D, il raw è la stessa H di rank4, e le ordinarie attive sono i tre P-only più l'altro slot Q. Denota \(\widehat K_i,\widehat L_i\) i loro kernel sinistro e destro (dim3). H via M è iniettivo su ciascuno, poiché coincide con \(\beta_{z_i}\) nei rispettivi margini. Per ogni k∈K, che è incluso in \(\widehat K_i\), se \(\mathscr T Mk \in M(\widehat L_i)\), il vettore corrispondente è esattamente \(z_i k z_i^{-1}\in\widehat L_i\), per nondegenerazione di \(\beta_{z_i}\) e \(\mathscr T=B^{-1}B^t\) come in C852. L'intersezione di \(\mathscr T M(K)\) (2D) e \(M(\widehat L_i)\) (3D) in 4D ha almeno una retta.

K proietta isomorficamente su X perché \(a_{\rm P}|R\) è una base; quindi il vincolo Q opposto su \(z_i k z_i^{-1}\) identifica esattamente la retta \(k_i=(r_i,x_i,0)\) dove \(x_i\) è l'asse X accoppiato al **rapporto spento** \(d_i\). Le due rette sono diverse. Ciascuna \(\tilde k_i=(r_i,-x_i/d_i,0)\) annulla tutte le b P-only e appartiene ancora a V=R+X. Quindi **il piano intero \(\mathscr T M(K)\)** è il raw di un piano su cui tutte le b P-only e tutte le a Q-active muoiono: cubica raw zero e H simmetrica. Dualmente \(\mathscr T^{-1} M(L)\) verifica lo stesso. L'isometria raw conserva il rango del Gram.

## Se un Gram fosse indefinito: riduzione al caso e=1

I parametri di C855 usa soltanto una coppia di piani cubicamente nulli con Gram indefinito collegati dal cosquare. Vale quindi anche qui la sua eliminazione dell'eccezione e la classificazione generica fino all'ultimo passo. Non è lecito usare direttamente e≠1 (era dovuto ai rapporti uguali). I soli residui sono \(e=1\), con \(\lambda=x+i y=\frac{3\pm\sqrt3}{2}+i\,\frac{\pm3-\sqrt3}{2}\), \(c=\mp2\sqrt3/3\), dopo la fase del piano, nel modello \(g=\lambda u+\bar\lambda w+c v+e f\). Dualmente si prende \(-\bar\lambda/e,-c/e,1/e\). Dato e=1, U contiene il radicale e ambiente, quindi la skew raw ristretta ha rank2. Per l'invarianza inversa di C850, esattamente uno dei due rapporti vale −1; rinomina i=1.

Per quel rapporto \(z_1=I\) su Mat₃, dunque il k₁ sopra soddisfa \(\tilde k_1=k_1\), \(M k_1\) è nel radicale skew, e tutte le P-only a,b lo ignorano. La covariante \(\varphi=(dF)_{M k_1}/3\) è su D **puramente Y***: \(T(k_1,k_1,d)\) fisico usa la parte X di \(k_1^2\) (la parte interna r₁² è scalare e D vi è ortogonale), tutte le P-only sono nulle, e gli eventuali slot Q contribuiscono soltanto tramite una loro a pura Y. In particolare \(\varphi M(R)=0\).

## Inversa esterna impone un autopairing nullo che il raw butta fuori

C850 dà \( (H^\#)^{-1}=B^{-1}-P G_R^{-1}P^\mathsf t\). Poiché \(\varphi P=0\) e la forma è puramente Y* in coordinate esterne, \(\varphi B^{-1}\varphi^\mathsf t=\varphi(H^\#)^{-1}\varphi^\mathsf t=0\): il blocco diagonale YY dell'inversa è zero.

Ma nel raw esplicito sopra, il vettore fisso \(M k_1\) non può avere v=0: l'equazione cosquare fisso allora dà u=w=0, e la retta v=0 nel suo piano avrebbe \(\rho\) Fourier nonzero. Scala a v=1. Le equazioni di punto fisso danno \(u=\omega\bar\lambda/[2(1-\omega^2)]\), \(w=\bar u\), e \(f-g=-\lambda u-\bar\lambda w-c\). Posto \(p=f+g\), il replay esatto dà il cubico \(3(p^2-1)/4\), quindi p=±1. Sul covettore differenziale fisico si ottiene esattamente
\[
  \varphi B^{-1}\varphi^\mathsf t=-p,
\]
nonzero in entrambi i casi e per entrambi i segni di λ. Contraddizione. Se l'ipotesi indefinita era su L anziché K, si dualizza. La prova non necessita che l'altro kernel sia anch'esso indefinito.

**Conclusione:** in tutto il residuo **W4/J2 reale** (grafico e rapporti distinti), sia K sia L devono avere Gram negativo semidefinito di **rango uno**, altrimenti indefinito e appena escluso. Restano quel sottocaso e W5. Nessun rank22 globale né chiusura del complesso. Identità in fmm_mixed_P_J2_distinct_ratios_indefinite_gate.py.
