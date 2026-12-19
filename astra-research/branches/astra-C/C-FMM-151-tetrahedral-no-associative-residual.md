# C-FMM-150/151 · Identità di curvatura: nessun residuo associativo tetraedrale

In caratteristica zero, nel template C102, **nessuna** modifica arbitraria supportata nei quattro spazi cubici simmetrici `S³(U_i)` rende il tensore residuo un'algebra associativa per il pairing di traccia. Conseguenze esatte:
- 4 orbite noncubiche + al più 9 cubi è impossibile (quindi nessuna formula ciclica corrispondente di lunghezza ≤21).
- In rank22 con 5 orbite e 7 cubi, il ramo C147 **con un wedge nullo è interamente escluso**, anche quando le tre forme binarie della quinta orbita hanno un fattore ripetuto. Rimane il solo ramo con due wedge scissi trace-active.
- Non è escluso 4+10, né il rank22 generale, né il ramo 5+7 scisso.

## Certificato compatto

Fissa le quattro orbite di Ballard, scrivi U_i per i loro supporti e T0 per la somma degli undici cubi del testimone. Il residuo di ogni possibile correzione tetraedrale è

    T = T0 + Σ_i H_i,     H_i∈S³(U_i).

T è simmetrico e `T(I,·,·)=B`, dove B=tr(YZ) in coordinate matriciali row-major zero-based. Siano `K_{ij;kl}= (T_i B^{-1} T_j - T_j B^{-1} T_i)_{kl}`, con T_i la slice i. Il commutatore delle moltiplicazioni è `B^{-1}K_{ij}`. L'identità universale, integralmente nelle 40 coordinate dei H_i, è

    K01;13 + K01;34 − K01;56 + K02;06 + K02;13
      + K02;37 + K02;46 − K12;34 + K12;37 = 1.

Dunque almeno un commutatore è nonzero. C150 ha trovato il funzionale in algebra lineare sulle 666 coordinate della curvatura; la scoperta modulare è stata ricontata per intero su Z. Il certificato indipendente C151 usa direttamente la trasposizione delle coordinate di B^{-1}, enumera e verifica esattamente tutti gli 861 monomi di grado≤2: unico termine residuo, costante 1. Nessuna ipotesi di genericità o precisione numerica.

Se il normalizzatore C102 usa il grafo, sul residuo simmetrico equivale a riflettere la parte traceless e fissare il centro, un'isometria di B che conserva ciascuno spazio S³(U_i); l'associatività è invariata. Il risultato copre quindi entrambe le possibilità del template.

## Perché chiude i due rami

Se T è somma di nove cubi, la slice centrale invertibile richiede tutti attivi a traccia e indipendenti. La base cubica normalizzata sul centro identifica T col prodotto diagonale (pesato nel pairing), quindi associativo.

Per cinque orbite con un wedge nullo, C147 dà una cubica binaria su P (dimensione2, perché le tre forme indipendenti darebbero wedge nonzero) e sette cubi. La centrale impone che la cubica binaria sia un blocco ortogonale nondegenere, separato dai sette cubi indipendenti su P^⊥. Il prodotto sul blocco binario è commutativo con unità (proiezione di I) e ogni algebra commutativa unitaria dimensione2 è associativa: nella base (1,x) basta il prodotto x² e la verifica su x,x,x si riduce alla commutatività. I sette cubi inducono il prodotto associativo diagonale su P^⊥. Quindi T intero sarebbe associativo, contro l'identità. In particolare non serve distinguere fattori ripetuti o confrontarsi con un bound esterno di border rank.
