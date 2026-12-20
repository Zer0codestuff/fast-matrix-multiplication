# C764 · Chiusura completa del doppio P grande con due triplette e difetto

Contesto p7 F2 split h_out=1, tutte le sette wedge vere e attive, due triplette sul nodo grande P e cubo puro sul piccolo Q. **Tutto questo sottoprofilo è impossibile sopra C.** La parte lunga era la chiusura di ogni ala singolare (C762). Con le due ali iniettive resta un'ostruzione di rango immediata, indipendente dalla posizione reciproca di K,L.

Sia D=R+X+Y, dim7. Chiama M la mappa di valutazione delle sei forme raw e W=dim im M≤5. La slice P si spezza `β_P=H_P+S_P` dove H_P è la somma dei due blocchi raw e S_P la somma delle tre dyadi ordinarie P-only, quindi **rank S_P≤3**. Sul D la bilineare fisica β_P ha kernel sinistro **Y** e destro **X**. C762 dice M|X e M|Y iniettive.

Poni D₀=ker M, di dimensione 7−W. Per d∈D₀ la riga S_P(d,·)=β_P(d,·). Queste righe sono **indipendenti**: β_P ha kernel sinistro Y e D₀∩Y=0 per l'iniettività raw sulla Y. Inoltre ciascuna annulla X, perché X è il kernel destro della metrica fisica β_P. Pertanto, nello spazio delle righe di S_P, ci sono almeno 7−W righe indipendenti che spariscono restringendo a X. Segue

```
rank(S_P|_{D×X}) ≤ rank(S_P)−(7−W) ≤ W−4.
```

Poiché β_P|D×X=0, lo stesso vale per **H_P|D×X**. Se W<4 si ha già contraddizione. Se W=4, H_P dovrebbe annullare tutta la plane raw M(X) di dimensione2, e dunque avere rango ≤2 su im M. Se W=5, H_P dovrebbe avere rango al più1 su M(X), pur essendo M(X) di dimensione2.

Ma H_P è la restrizione della bilineare **nondegenere** nel 5D ambiente di bilancio raw `Γ₁ Σf_i+Γ₂ Σg_i=0`. Infatti, ciascuna delle due parti Fourier a media zero è un blocco ciclico 2D invertibile, e la loro somma diretta è ortogonale alla retta delle medie `(1,1,1;−λ,−λ,−λ)`; su tale retta il coefficiente è `Γ₁+Γ₂λ²=Γ₁(1+λ)≠0`. Per W=4 una restrizione di una bilineare invertibile 5D ha rango **almeno3** (il radicale destro ristretto ha dim≤codim 1); per W=5 è invertibile e ha rango2 sulla retta-piano M(X). Entrambe contraddizioni.

Non serve rank S_P=3 esatto, né alcuna ipotesi su K∩L, né una nuova enumerazione dei kernel. Dualmente si può fare la stessa sottrazione di colonne. Insieme a C635 chiude questo doppio P per h_out=0 e h_out=1; per p7 F2 split h_out=1 restano, in particolare, i nodi ripetuti **eccezione+cubo** (tripla sul P grande con supporto esterno, o sul Q piccolo; le binarie residue indicate in C640/C644). Nessun lower bound globale rank22.
