# C-FMM-158 · Intera famiglia C144: complemento di border rank almeno 13

Per la famiglia esatta C144 di dieci cubi residui con quattro correzioni pure e a b c d = 1, il complemento tracefree non può avere 12 prodotti **neanche senza simmetria ciclica**, per nessuna specializzazione nonzero in caratteristica zero, complessa o reale. Questo non è un limite globale per MM3, né per altri componenti del rilassamento 40D.

Il complemento ha fattori nello spazio dimensione8 traceless; ne usiamo le prime otto coordinate (la nona è la negazione della somma delle diagonali note). Proiettiamo il primo modo con la matrice intera 7×8 riportata nel certificato C158. La Koszul p=3 del tensore 7×8×8 ha per un singolo prodotto rango20, dunque una decomposizione (anche al bordo) in dodici prodotti implica rango≤240.

Nel controllo C155 sono stati scelti 241 pivot monomiali nonzero, nell'anello Q[a^{±1},b^{±1},c^{±1}] con d=1/(abc). Ne segue un minore 241×241 unità Laurent, verificato indipendentemente da C158 assemblando il tensore, il solo minore selezionato e il suo determinante con frazioni esatte e indici memorizzati. Il determinante è

    31211319572895358345491386711828146516285454189187195322919417066972774400000000 · a^(−2) b² c^(−2).

È nonzero a tutti i punti della famiglia. Il file C-FMM-158-uniform-complement-minor-audit.json registra proiezione, righe e colonne, e la routine fmm_tetrahedral_defect_complement_uniform_minor_audit.py ripete esattamente il controllo dai pivot C155. C145 resta come collaudo modulare generico precedente, non è necessario alla prova universale.
