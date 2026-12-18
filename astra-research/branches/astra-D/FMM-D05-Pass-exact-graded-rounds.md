# D05 — Due proiezioni di grado per una variante interamente esatta dei round di Pass

**Portata.** Derivazione del medesimo limite costruttivo 9/4 di Rafael Pass, senza trasformare un algoritmo di bordo in esatto. Non migliora l'esponente, non garantisce costanti minori (il secondo tensore può peggiorarle), non pretende un circuito competitivo. L'audit indipendente C07 verifica la prima proiezione; qui si descrive anche una **sostituzione diversa del Lemma 3.4**, poi si ricontano esplicitamente le dimensioni. Riferimento: [Pass v2](https://arxiv.org/abs/2610.28627), Teorema 3.1, Lemmi 2.8, 3.2, 3.4, 4.1, 4.2, Teorema 4.3.

## 1. Prima proiezione: tipi Full/Mid

Nell'equazione (6) di Pass il canale ε compare solo dall'ingresso destro del bersaglio Mid alle uscite Full; il Mid è già esatto, e la ricorrenza per i Full non crea altri archi. Fissato un sinistro, il realizzato è (diagonale Full/Mid) + ε H, con H orientato strettamente Mid→Full. Nella duale a sinistro comune (scambio destra/uscita, Lemma 2.8) H si traspone ma si scambiano contemporaneamente i nomi Full/Mid: l'orientamento rimane Mid→Full. Nelle basi standard traslate, F(A)^T = J_b M(A) J_s, con J inversione dell'ordine dei coefficienti, senza cambiare A. Nei tensori, ogni errore aumenta il numero di coordinate di tipo Full; restrizione simultanea dell'ingresso destro e dell'uscita alle parole di peso d conserva soltanto la diagonale. Si può porre ε=1 già nei fattori. Valido su Z, e linearità nel sinistro estende la verifica da sinistri semplici a tutti i sinistri. I tipi rimangono parole potenzialmente diverse, non si forza la stessa rinomina sul sinistro.

Per c≥2 e d≥1, si ottiene un SL-PP *esatto* di W parole bilanciate, con W almeno (c+2)^(2d)/(d+1) arrotondato all'intero inferiore come nel Lemma 3.2, e N=c^(2d) sorgenti. Scegliere lo stesso W per tutte le lunghezze a,b compatibili. Il singolo bersaglio, dopo rinomina, sarebbe T^d_(a,b), ma prima si deve rendere indipendente il sinistro.

## 2. Seconda proiezione: pendenza del grado di Taylor, non ε=1 nel Lemma originale

Il Lemma 3.4 originale usa A(i+εj)≡A_i mod ε. La prima proiezione non autorizza ε=1 lì. **Sostituirlo:** concatenare le N sorgenti, come Pass, così che una chiamata di forma S[1,1,N] processi un A comune. In un campo con 2W−1 punti distinti, interpolare A(X) di grado ≤W−1 con A(i)=A_i in W nodi distinti. Per ogni i codificare W blocchi destri come il polinomio

    B_i'(X) = sum_(j=0)^(W−1) (X−i)^j B_{i,j}.

Valutare il SL-PP *esatto* a 2W−1 punti e interpolare ordinariamente il polinomio P_i(X)=F_i(A(X),B_i'(X)), di grado ≤2W−2. Il coefficiente di (X−i)^j ha come termine diagonale F_i(A_i,B_{i,j}), più contributi con **soli** indici di destra <j e sinistri eventualmente misti. Il risultato è esattamente il prodotto indipendente + un errore strettamente crescente nel grado di colonna lungo destra/uscita. Nessun parametro formale; tutto lineare fuori dalle sorgenti.

Prendere k prodotti tensoriali del blocco precedente, con le liste di variabili disgiunte. L'errore che coinvolge almeno un fattore strettamente triangolare aumenta la somma dei k indici. Proiettare destra e uscita su una medesima somma di grado, con numero di colonne

    G >= W^k/(k(W−1)+1).

Il max esiste per media sui k(W−1)+1 gradi, ed è indipendente dalla geometria delle lunghezze. Sulla diagonale rimangono bersagli esatti con sinistri indipendenti. La proiezione agisce sul solo indice di colonne condiviso da destra/uscita; la forma tensoriale e i sinistri non cambiano. Formalmente la legge vale su input di base decomponibili e si estende per bilinearità a tutte le matrici; a livello di liste, il tensore di somme dirette è la somma sui multi-indici, e la diagonale sceglie la medesima lista del bersaglio anche sul sinistro.

Tra le W^k forme orientate, conservarne esattamente G (sorgenti immutate) e solo ora rinominare indipendentemente ciascuna. Si ottiene un PP *esatto* di G copie di (T^d_(a,b))^⊗k[1,1,G], da S=(2W−1)^k copie di (T^d_(a,b'))^⊗k[1,1,U], U=N^k. Fonti e bersagli hanno la forma T^(dk) con liste di variabili canoniche; i fattori di shape si sommano/tensorizzano regolarmente.

## 3. Conteggio dei round, senza applicare Bini

Generalizzare il Lemma 4.2: il singolo mezzo-round, col tensore delle due permutazioni di ruoli, usa al più S³ sorgenti per G³ bersagli. Lasciando invariate le dimensioni di Pass, porre Λ=floor(G/U)², B=ceil(S³/G³), usare padding a B G³ sorgenti e ripetere B volte il secondo mezzo-round. Un round completo ha coefficiente di batch Γ=B² al posto di 64. I bersagli sono G³ copie di Q^(dk)_(L,L) di lato G²Λx e le sorgenti ΓG³ copie di Q^(dk)_(L',L') di lato G²x (il lato prima del padding è U²Λx≤G²x). Le due terne di lunghezze usano gli stessi G,S,U. Con ρ=1+3/(c−1), Pass prende δ_L=ceil((3L−1)/(c−1)) e L'=L+δ_L≤ρL+1: l'ipotesi cδ_L≥a+2b−1 vale per a=L e L'.

Dopo h round, lato G²Λ^h e ≤G^9 Γ^h (2L_h−1)^(6dk) multipli scalari, scegliendo in uscita un singolo bersaglio. Qui si usa la stessa valutazione esatta delle sorgenti di Pass (Lemma 2.3); sul Q nessun problema di numerosità dei punti. Dunque la soglia asintotica per iterazione h è

    α = [log Γ + 6dk log ρ]/log Λ.

Fissato c,d con W>N, si manda k a infinito: log G=k log W+O(log k+log W), log Γ=6k log((2W−1)/W)+O(log k+log W), log Λ=2k log(W/N)+O(log k+log W). Rimane

    [3 log((2W−1)/W) + 3d log ρ] / log(W/N).

Con d→∞, log(W/N)=2d log((c+2)/c)+O(log d), se si è scelto il W previsto dal Lemma 3.2. Pertanto la soglia tende a 3 log ρ/[2 log((c+2)/c)], che a c→∞ tende a 9/4. Per ogni τ>9/4 si fissano c,d,k nella successione di scelte, poi si fissa h per ottenere r<v^τ. **L'identità bilineare finita è già esatta**, senza invocare il Lemma 2.4 di Pass. La ricorsione ordinaria di Pass resta applicabile; le interpolazioni necessitano denominatori razionali invertibili, non si afferma una specializzazione uniforme a tutti gli anelli. Le stime non rivendicano un miglior rapporto a parametri finiti.

## Artefatti

audit_C07_balanced.py: calcola dal gadget di Pass 442.564 coefficienti in cinque geometrie del blocco bilanciato con la duale, zero errori e errori fuori proiezione nonzero. c08_taylor_check.py: verifica mediante interpolazione razionale a nodi ordinari la seconda triangolarità per W=2,…,6, diagonale esatta e ricombinazione di due blocchi. Le prove generali sono per il supporto di grado, non inferite dai casi finiti. Nessuna pubblicazione o caricamento.
