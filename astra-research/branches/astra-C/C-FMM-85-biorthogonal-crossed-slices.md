# C-FMM-85 · Una contraddizione biortogonale chiude tutti i residui ricchi del pilot

La firma è quella singola C65 (10 coppie + 2 fissi, lunghezza22). Il pilot di nove semi HK11 C78 ha verificato 2.779 rami di rapporti/posizioni dei fissi/terne di Cauchy–Binet sulle componenti con **almeno tre vecchie colonne potenzialmente attive** nella relazione dispari. C79 chiude 2.751 con tagli di supporto fino a quattro. Dopo raffinamento con i supporti estesi e gli span congiunti delle righe/colonne di tutti i covettori (C80), rimangono otto profili di supporto nei due semi 8 e 9 e dieci loro strati del parametro. C85 chiude tutti e otto i profili, a tutti i rapporti ammessi, con il seguente argomento strutturale indipendente da SMT, numerica o grandezza dei coefficienti.

## Lemma del doppio incrocio

Supponi che esistano esattamente tre coppie J={i,j,k} attive nel coefficiente Y dispari-dispari, pur con possibili fissi attivi in quella coordinata. La slice è
I = P diag(t) Q^T,
con le tre colonne P=(p_i,p_j,p_k), Q=(q_i,q_j,q_k), dunque Q^T P = diag(t)^(-1). Le due basi dispari sono biortogonali.

Trova una contrazione sul fattore pari A con supporto esatto {i,k} e bersaglio misto nonzero di rango1, la cui retta su Z dispari sia L. Trova una contrazione sul fattore pari C con supporto esatto {j,k} e bersaglio misto nonzero di rango1, la cui retta su X dispari sia M. Se L e M non sono ortogonali, nessun completamento esiste:

1. Nel primo misto spurio, la relazione tra q_i e q_k impone che i due fattori misti v_i e v_k siano zero, per indipendenza.
2. Nel secondo misto spurio, la relazione tra p_j e p_k impone u_j=u_k=0, per indipendenza.
3. Il primo bersaglio nonzero è quindi servito dal solo i, per cui q_i genera L. Il secondo è servito dal solo j, per cui p_j genera M.
4. Si ottiene q_i^T p_j nonzero, contraddizione con biortogonalità perché i≠j.

In tutti gli otto profili, le due contrazioni sono A pari alla coordinata (indice neutro=0, indice pari B=1) e C pari a (indice pari C=1, indice neutro=0); entrambi i bersagli selezionano la stessa direzione neutra 0. Si verifica che i=8 e j=9 (indici base0), con il termine k=10 o k=11 a seconda di quale dei due è fisso. I coefficienti di contrazione verificati sono costanti o multipli nonzero del parametro (non ci sono perdite ai rapporti eccezionali nonzero). Il certificato trova pairing 1 per tutte le posizioni.

**Ambito:** chiude integralmente il pilot sulle componenti ricche considerate; non si è ancora completato il riconto delle estensioni a due vecchie colonne per questi 85 semi, né si esclude in generale la firma 10+2 su C. Si può applicare il nuovo taglio direttamente ai casi futuri, senza chiamare il solver. I negativi finiti C84, la ricerca numerica C81 e le esclusioni parziali C82/C83 non servono alla conclusione.

**Riproduzione:** fmm_involution_hk_biorthogonal_cross.py → C-FMM-85-four-support-biorthogonal-cross.json (otto profili, pairing esatti). I passi precedenti sono fmm_involution_hk_coalesced_mixed.py, fmm_involution_hk_coalesced_refine.py, fmm_involution_hk_all_contraction_dimensions.py.
