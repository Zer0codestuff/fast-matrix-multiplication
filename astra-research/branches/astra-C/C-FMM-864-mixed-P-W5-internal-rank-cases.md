# C864 · W5: ali coincidenti escluse per ogni J, e rango interno del grafico singolare J2

Contesto C833/C834, W=5 e due ali iniettive, J numero di Q-active anche P-attive. Questa nota estende l'argomento C861 senza usare J0 e separa il ramo J2 grafico con blocco interno singolare.

## Nessuna coincidenza delle ali raw anche con J=1,2

Se M(X)=M(Y), allora il kernel raw D₀ di dimensione2 sta tutto in X+Y. Le righe di S_P lungo D₀ sono due indipendenti e puramente Y* (perché coincidono con beta_P), così row(S_P) contiene **tutta Y***. Dualmente col(S_P) contiene tutta X*. Inoltre row(S_P) contiene le J pure direzioni X* delle Q attive (le cinque famiglie ordinarie sono indipendenti, dunque ogni b con coefficiente P nonzero appartiene davvero al supporto); col contiene le J pure Y*. In row, questo dà 2+J direzioni puramente esterne contro dim S_P=3+J: la restrizione di row(S_P) a R ha rango≤1. Lo stesso vale per col. Quindi le b e a P-only su R hanno rango≤1, K,L sono entrambi completamente interni 2D e si intersecano nontrivialmente. C861 (skew e gradiente all'asse e nel raw pieno) lo vieta. Dunque un kernel raw **non grafico** ha sempre \(\dim D_0\cap(X+Y)=1\), non 2.

## J2, grafico: al più una delle due famiglie interne perde rango

Qui D₀ proietta R in un piano nondegenere o degenere di dim2, non importa. Le righe \(S_P(D_0,.)=\beta_P(D_0,.)\) forniscono in row(S_P)|R esattamente il duale di quel piano, dim2; lo stesso per le colonne. Le famiglie Q sui due lati annullano R. Quindi ogni famiglia P-only su R ha rango almeno2. Se entrambe avessero rango2, i loro span su R coinciderebbero col duale dello **stesso** piano \(\mathrm{proj}_R D_0\); la normale fisica nonzero sarebbe quindi in K∩L, impossibile per W5. Ne segue che nel ramo \(A=S_P|R^2\) singolare **una famiglia interna è base e l'altra ha rango esattamente2** (se entrambe basi A invertibile). Dopo dualità si può imporre a_P|R base, b_P|R rango2, con \(L\cap R=(\mathrm{proj}_R D_0)^\perp\) retta e K∩R=0. Nel reale C849 esclude inoltre \(v|L=0\), che richiederebbe una a P-only pura X* incompatibile con la base interna.

Nel ramo J2 non grafico, l'intersezione raw alare è ora una retta: row(S_P) contiene X* pieno (J=2) e una pura Y* dalla retta dark esterna; col duale. Quindi entrambi i ranghi delle famiglie interne sono ≤2, in contrasto netto col ramo grafico singolare. Queste sono solo localizzazioni di rango, non una chiusura ulteriore.
