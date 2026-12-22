# Revisione indipendente del dossier Hermitian dual banks (B)

Ambito richiesto: partizione quoziente, traslazione fisica, norme/banche, comparator matched q81. **Non ho trovato un errore in questi quattro passaggi.** Il nastro dei prodotti è verificato separatamente da F e non è attestato da questo audit.

## Partizione e trasporto

Su K=F_(r²), la biiezione \(t(a)=-\bar a\) è un'involuzione anche in caratteristica2. Identificare il secondo indice quoziente x con t(x) rende centrali precisamente le q coppie diagonali. Ogni coppia nonordinata a<c dà i due quozienti outer (a,t(c)), (c,t(a)) una volta; nessun'altra coppia potrebbe dare quelle posizioni, indipendentemente da come sia scelto l'ordine totale. L'intercetta cambia da b a \(e=b+(a-c)t(c)\), traslazione biiettiva su K, quindi la copertura si alza all'intera fibra fisica senza collisions. Le centrali, una per retta e una per punto, vanno computate esattamente una volta anche se una è usata come medio da più path o da nessuno.

Con x=t(c) si ha \(cx=-N(c)\), quindi \(e=y+N(x)\) e \(Q\) appartiene alla centrale C. Con w=t(a),
\[
v-(aw+b)=N(c)+N(a)-a\bar c-c\bar a=N(a-c)\ne0.
\]
Le due rette e i due punti del path sono distinti; nessun caso self-loop nello scarto \(a\ne c\). Anche char2 soddisfa le equazioni. Per il controllo di ciclo, da \(T(Q)=-\operatorname{Tr}y-N(x)\), \(U(L)=N(a)-\operatorname{Tr}b\), la differenza \(d=U-T=N(a+\bar x)\) e il passo manda (U,T) in (T,T−d). Due passi lasciano a,x uguali e traslano b,y di d; periodo esatto 2p per d≠0, perché uno step dispari scambia due slopes distinti e la caratteristica è p. Questo non è necessario alla copertura, che è già esplicita sul quoziente.

## Banche e comparator

A foglia (a,b) fissata il terminale è \((-\bar a,b-N(a)+d)\). È quindi una funzione esattamente di d; distinti d danno ordinata distinta, e ogni (a,b) è una riga di input distinta. La norma è in F_r e nonzero per \(a\ne c\); per ogni a ci sono al massimo r−1 valori differenti e l'ultima slope non contribuisce. Il conto è
\[
 3\frac{q^2(q-1)}2+2q^2+
 2q\sum_a|\{N(a-c):c>a\}|
 \le (3q^3+q^2)/2+2q(q-1)(r-1).
\]
Il numero di banche centrali è q² **incluse** quelle senza vicini nella direzione del cammino; ce n'è un paio di prodotti per banco. L'argomento conteggia gate disgiunti come ledger, non presume che i loro valori numerici siano sempre diversi.

Replay indipendente audit_B_hermitian_dual_banks.py, senza importare B, verifica ogni fibra/edge fisico a q=4,16,9,81, con polinomi irriducibili controllati dal fatto che ogni nonzero ha inverso. A q81 uso esplicitamente x⁴+x+2 e ordine numerico delle coordinate base3 come nel dossier (il numero esatto dipende dall'ordine, l'upper no). Verifica 531441 incidenze, 262440 cammini, 6561 centri, 46656 terminali; \(\sum_a|\{d\}|=576\). Il prodotto è \(787320+13122+93312=893754\). L'ordine conta per il termine terminale; questa è una conferma del conteggio dichiarato, non un'ottimizzazione dell'ordine.

Comparator pinned, [cycle-mask-review al commit specificato](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/458fcf82dcc4d3cf482bd939202715054240e3f7/astra-research/branches/ultra-five-square-lifting/integral-lita/synchronized-pencils/cycle-mask-review/README.md): stesso contracted width2 e stesse q³ incidenze, 87480 sei-cicli da 11 e 6561 residui da 2, cioè 975402. Differenza q81 81648. È anche 13608 sotto il più recente reciprocal-orbit q81 a 907362, ma non sotto una pretesa ottimalità globale: il pinned è un packing di cicli, non un lower di algoritmi arbitrari. q9 è controllo negativo: 1386 contro1350. Nota non è una dimostrazione di MM densa.

**Verdetto:** delta di partizione/traduzione/norme e comparator verificato; replay include campi quadrati di caratteristica2 come controllo indipendente. Nessuna verifica duplicata del nastro.
