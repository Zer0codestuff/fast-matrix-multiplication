# C-FMM-86 · Dal lemma biortogonale a un proiettore esatto per ogni supporto dispari

Sia J il vero supporto nelle coppie del coefficiente dispari-dispari, di cardinalità m, e siano P,Q le matrici 3×m dei due fattori dispari. I fissi non entrano nella slice dispari-dispari. Scrivi D=diag(t_i) su J. La slice target è I3=P D Q^T, e dunque

    G = D Q^T P,
    G^2 = G, rank(G)=3;
    R = I_m - G,
    R^2 = R, rank(R)=m-3.

Tutte le identità seguono moltiplicando la slice I3; per il rango, P deve essere suriettivo e D Q^T iniettivo. Questo è esatto su ogni campo per il quale il modello a orbite è valido. Se m=3, R=0, cioè la biortogonalità C85. Se m=4, R ha rango1 e la sua maschera nonzero è un rettangolo (quozientare la diagonale soltanto *dopo* questa osservazione). Più esplicitamente R=u v^T con v^T u=1, e per i≠j si ha t_i q_i^T p_j = -u_i v_j. Se due entrate opposte in un minore 2×2 disgiunto dalla diagonale sono forzate nonzero da contrazioni direzionali, mentre una delle altre è forzata zero, si ottiene già una contraddizione senza risolvere coefficienti centrali. In generale tutti i minori (m−2)×(m−2) di R si annullano; sui blocchi disgiunti dalla diagonale ciò impone cap di rango agli accoppiamenti delle rette dispari determinate dai misti.

L'identità non pretende di escludere da sola alcun supporto m≥4. Programma di prosecuzione: ricavare rette dispari dalle contrazioni quando i termini centrali opposti sono già forzati a zero; mantenere il pattern vero di pairing tra quelle rette; imporre il rango del difetto R, anche sul ramo dei supporti a quattro coppie che la biortogonalità C85 da sola non tocca.
