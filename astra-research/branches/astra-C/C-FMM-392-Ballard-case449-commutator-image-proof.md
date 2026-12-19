# C392 · Novupla Ballard 449: rango9 con ostruzione di immagine dei commutatori

La novuple con IDs [1,2,3,5,10,11,13,17,18] ha rango9 esatto in caratteristica zero. Restringi i tre modi alla forma concisa 5×6×6 (prima gamba modo 1, con basi delle righe esatte). Il seguente argomento è necessario per una ipotetica decomposizione di rank r≤8.

## Fattorizzazione dei commutatori
Fissa una slice invertibile M₀, con tutte le coordinate della decomposizione nonzero. Dopo normalizzare per M₀, le quattro altre slice M_i si scrivono (M_i=X D_iY), (XY=1_6), con D_i diagonali r×r. La proiezione (Q=1-YX) ha rank r−6≤2 e fattorizzazione Q=JK. Pertanto ([M_i,M_j]=A_j B_i−A_i B_j), dove (A_i=XD_iJ, B_i=KD_iY). Su (K^4) associa ai fattori i due vettori di forme (a_sin K^4⊗K^6), (b_sin K^4⊗(K^6)^*). Il tensore (sum_{i<j} e_i∧e_j⊗[M_i,M_j]) è (a segno comune) (sum_{s≤2}a_s∧b_s). La sua Koszul (F:Λ¹(K⁴)⊗K⁶→Λ³(K⁴)⊗K⁶) fattorizza per due copie di Λ²(K⁴), dim12: a destra wedge con b_s, a sinistra wedge con a_s. Se rank F=11, almeno uno dei fattori sinistro/destro ha rank11, perché se entrambi rank12 la composizione ha rank12. Se un fattore ha rank11, la sua immagine (o immagine trasposta) è precisamente quella di F (o di Fᵀ).

Calcola quindi i due spazi lineari di possibili fattori: (W_A={a:operatorname{im}(a∧−)subseteq operatorname{im} F}) e (W_B) analoga su Fᵀ. Per la parte destra usa l'identificazione duale ((Λ¹)^*=Λ³) e ((Λ²)^*=Λ²) tramite il volume; la trasposta è ancora una wedge-map, a segno globale. Se dim W_B=1, il fattore destro non può avere rank11: due wedge map proporzionali coprono al più 6D. Quindi il sinistro ha rank11 con a_s∈W_A. Ci deve allora essere una soluzione al sistema **lineare** (C=sum_{s=1}^{dim W_A} a_s∧b_s) in b_s per una base di W_A, anche permettendo il coefficiente indipendente di ciascuna base.

## Audit e scelta delle ancore
In C-FMM-388-Ballard-case449-general-position-audit.json si scelgono 33 ancore ((1,t,t²,t³,t⁴)) distinte e invertibili; le altre quattro slice sono gli input standard. Qualunque fattore nonzero nel modo 5D ha al più quattro zeri su questa curva. Con massimo 8 termini, una delle 33 ancore ha tutte coordinate attive. Ciò evita di assumere genericità della particolare carta o robustezza di una dimensione calcolata ad un punto.

Su **ciascuna** delle 33 ancore si ha rank F=11, dim W_A=3, dim W_B=1. Il sistema lineare necessario, permettendo tre vettori b_s indipendenti, ha rango 9 e il suo aumento con i sei coefficienti del tensore ha rango10. Dunque non esiste la fattorizzazione wedge. Secondo calcolo indipendente: fmm_Ballard_449_commutator_second_audit.py, risultato C-FMM-390-Ballard-case449-commutator-independent-audit.json con 33 ancore verificate. Tutto con aritmetica esatta. La decomposizione originaria dei nove termini dà il limite superiore.

**Conseguenza:** rimangono soltanto i rappresentanti 273 e 352, cioè sei sottosomme concrete su 817.190, senza classificazione. Non prova MM3 rank≥23 globale.
