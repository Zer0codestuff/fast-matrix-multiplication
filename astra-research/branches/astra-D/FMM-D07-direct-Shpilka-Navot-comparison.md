# D07 — Comparatore diretto Shpilka/Navot, ottimizzato e non un lower bound

**Esito:** dal percorso pubblico di [Shpilka, TR26-281, §§5.2, 6 e 7](https://eccc.weizmann.ac.il/report/2026/281/download/) più [trasporto integrale Navot, §§3–4](https://raw.githubusercontent.com/selanavot/omega_le_nine_quarters_all_rings/main/paper/paper.tex) si estrae direttamente una base sufficiente con

    log v = O(δ^−17/2 log^7(2/δ))

anche su Z, migliorando il conto ottenuto seguendo alla lettera le scelte numeriche del Teorema 1.2. Non si dimostra che nessun altro uso di quegli strumenti possa dare di meglio. L'audit C10+D06 dà l'esplicito maggiorante log v=O(δ^−7/2 log²(2/δ)), minore di questa **particolare** estrazione ottimizzata. Non confrontare coi numeri di rango reali di Wells 313 come se fossero lo stesso record.

## 1. Un raddoppio di Shpilka perde O(q^−2), non O(q^−1)

Nella prova del Lemma 6.5, prima delle approssimazioni ottenute con midpoint, per il passo diagonale i il guadagno ideale è

    ((i+1)/i)·(1+1/(3i+1)).

Nel testo si usa un minorante volutamente conservativo sul secondo fattore. Esattamente,

    (1+1/(3i+1))³
      = ((i+1)/i)·(1−(2i+1)/[(i+1)(3i+1)³]).

Il termine sottratto è O(i^−3). Moltiplicando per q≤i<2q si ottiene guadagno 2^(4/3)(1−O(q^−2)). Col Lemma 6.3, O(log q) midpoint per ogni direzione bastano: basta scegliere k tale che 2^(1−k)=O(q^−3), per perdere anch'esso soltanto O(q^−2) dopo 2q passi.

Si prende q=Θ(δ^−1/2), con costante abbastanza grande, e J=Θ(δ^−1 log(2/δ)) raddoppi. La taglia finale del polinomio è A=q·2^J, log A=Θ(J). La valutazione finale è ϕ≥q·2^(4J/3)·(1−O(q^−2))^J; quindi il deficit logaritmico rispetto a (4/3)log A è O(log q+J/q²) e il rapporto finale di esponente perde O(δ) con margine controllabile. Il numero di mosse della derivazione è S=O(J q log q)=O(δ^−3/2 log²(2/δ)).

## 2. Parametri del catalizzatore, non quelli del testo scelti per comodità

Lemmi 6.7/6.2: da N copie del tensore quadrato iniziale si costruisce la degenerazione catalitica di un prodotto M_r, con

    log r/(2N) ≥ log ϕ−2S log(N+1)/N.

Per il bound superiore su r non serve moltiplicare il fattore 3^(2N) attraverso tutti i nodi: un flattening sull'identità catalitica cancella il rango positivo della corrispondente gamba di E. L'investimento diagonale è C^S per una costante assoluta C e il seed ha dimensione polinomiale in A; quindi log r=O(S+N log A).

Tenere distinte la potenza t prima dell'estrazione e il numero R di riusi dopo la preparazione. L'investimento diagonale prima dell'estrazione costa O(S t) copie di Q, perché C^S è anch'esso elevato a t. Esattificare i ≤2S stadi singolarmente dopo la potenza costa O(S(N+log t)) copie aggiuntive, contando il logaritmo del numero di copie identità. Preparare una volta E^⊗t costa O(S N t) copie. Pertanto si arriva a lato v=r^(tR) dalla quantità

    m = R [ N t + O(S t + S(N+log t)) ] + O(S N t)

di copie del seed. Le scelte N,t,R=Θ(S/δ), con costanti sufficienti, fanno perdere una frazione O(δ) sul rapporto m/(RNt), e ammortizzano 2S log(N+1)/N nella soglia α. Questo conto tiene esplicitamente il costo S t; sarebbe errato porre N=O(S) soltanto perché il termine logaritmico del rate lo ammetterebbe. Si ottiene log v=O((S/δ)^3 log A)=O(δ^−17/2 log^7(2/δ)).

## 3. Trasporto su Z nel medesimo conto

- Per la separazione condivisa, sostituire i periodi normalizzati di Shpilka con i due periodi consecutivi di Navot, entrambi ≤6M per M settori. Senza dividere, applicano le medesime restrizioni con il tensore bersaglio scalato dal periodo q. Il fattore assoluto per passo cambia soltanto la costante C sopra (prodotto di sei orientazioni). Dopo la potenza t i due moltiplicatori q^t,(q+1)^t sono coprimi.
- Estrarre il coefficiente intermedio come in Navot, sommando restrizioni polinomiali, e poi discendere dall'algebra ciclotomica libera monica alla coordinata di 1. Per ciascuno dei due rami il logaritmo del costo delle copie è O(N+log t) dopo la potenza perché M≤3^N, il grado locale è O(M²+N), e il grado ciclotomico è ≤6M. La patch Bézout combina i due in una sola identità esatta di quello stadio; la somma dei log sui ≤2S stadi è precisamente il termine O(S(N+log t)) già tenuto. Non si accumula il costo della discesa moltiplicandolo per t per errore: prima si prende la potenza nella stessa algebra e solo dopo si discende.
- Per valutare il tensore terminale Q(A,A), Navot applica un'interpolazione intera con norma coprima in una estensione libera per ciascun primo necessario. Una scelta esplicita: aggiungere una griglia di interi 0,…,h−1, h≤2A−1; i soli primi cattivi sono <h. Per ciascuno, l'algebra di un'estensione finita di grado ≤ceil(log₂ h) fornisce nodi distinti e quindi una norma non divisibile per quel primo. La patch usa al più h+1 rami, ognuno con costo ≤max(1,ceil(log₂ h)²) dopo la potenza, dunque log dell'overhead O(log A). Ciò è assorbito nello slack disponibile (non richiede la patch simultanea D06). Questo dà effettivamente una singola identità intera per il v di sopra, non solo un algoritmo su campi separati.

## Interpretazione

L'estrazione non pretende di essere ottima. Migliorare i tempi/base di Shpilka con midpoint più accurati, uso dei catalizzatori non ancora analizzato, o un differente trasporto integrale potrebbe cambiare il confronto. Il risultato C10+D06 è un contributo quantitativo **di costruzione** su tutti gli anelli, non un nuovo upper bound sul valore di ω, una nuova dimostrazione di portata all-rings in assoluto, un nuovo piccolo formato, oppure un miglior tempo pratico. Per la soglia «pari a Wells 313» consiglierei di aspettare un confronto più ampio e un audit indipendente ulteriore prima di un avviso: è interessante e verificabile, ma il confronto numerico appena fornito è con un percorso di due lavori, non con una migliore base nota impossibile da aggirare.
