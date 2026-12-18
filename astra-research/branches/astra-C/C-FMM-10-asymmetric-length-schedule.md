# C-FMM-10. Round esatti senza bilanciare le lunghezze e base con log O(δ^−7/2 log²(1/δ))

Estende C-FMM-09 cambiando **solo** l'aggiornamento delle due lunghezze. L'obiettivo è la dimensione sufficiente della base esatta a esponente `9/4+δ`, non il valore limite di ω. Non serve imporre a=b nelle sorgenti di tutti i round: al passo successivo basta che la forma canonica sia la medesima famiglia `Q_(a,b)`, con lunghezze note, e gli stessi conteggi `M,J,u,β`.

## Ricorrenza esatta e guardie

Comincia in `(a,b)=(1,1)`. Usa un mezzo turno in cui cresce la seconda lunghezza al minimo valore intero permesso dalla guardia di Pass, poi scambia le variabili canoniche e ripeti con la prima lunghezza. Ritornando all'orientazione originale, il round è

```
b' = b + ceil((a + 2b − 1)/c);
a' = a + ceil((b' + 2a − 1)/c);
Q_(a,b) → Q_(a,b') ≅ Q_(b',a) → Q_(b',a') ≅ Q_(a',b').
```

La prima e la seconda guardia sono automatiche per costruzione; il cambio intermedio è la simmetria canonica di Pass (quella che vale dopo Taylor, non l'aggregato C07). La contrazione `R=floor(J/u)^2` e il padding `Γ=ceil(β³/M³)` rimangono identici. La valutazione terminale con `(a_k,b_k)` invece di `(ℓ_k,ℓ_k)` ha costo `(a_k+b_k−1)^(6d)`; tutti i fattori Full/Mid o scambiati hanno la stessa effort `a_k+b_k−1`. L'identità di lato `v=J²R^k` ha pertanto rango ≤`M³ Γ^(2k) J^6 (a_k+b_k−1)^(6d)`.

## Perron e cancellazione di primo ordine

Poni x=1/c. Usando `ceil(w)≤w+1`, la crescita è dominata componente per componente da

```
[a']   [1+2x+x²  x+2x²] [a]   [1+x]
[b'] ≤ [x        1+2x ] [b] + [1  ].
```

Il determinante è `(1+2x)^2`, la traccia `2+4x+x²`; il valore Perron è

```
λ = 1+2x+x²/2 + (x/2) sqrt(4+8x+x²)
  = 1+3x+(3/2)x²−(3/8)x³+O(x^4).
```

Per tutti i piccoli x positivi un autovettore positivo normalizzato ha entrambe le componenti limitate sopra e sotto da costanti (per esempio dal rapporto tra `λ−1−2x` e x, che tende a 1). Sommando la serie geometrica degli errori di arrotondamento si ha `a_k+b_k=O(c λ^k)` uniformemente in k,c. In formule:

```
log λ = 3x−3x²+(33/8)x³+O(x^4),
(3/2) log(λ)/log(1+2x) = 9/4 + (3/32)x² + O(x³).
```

Per confronto, il round che forza i due incrementi ad essere uguali usa `ρ=1+3/(c−1)` e ha un termine di ordine 1/c. Il programma presente cancella quel termine senza ritoccare il packing primale o ampliare il rango locale.

## Stima quantitativa

Rifai la scelta C09 con `d=ceil(c^5 log c)`, `r=ceil(c² log c)`, strato h modale e lati della griglia `q_grid=ceil(M^(1/r))`. Allora `log M=Θ(c^4(log c)^2)`, `log q_grid=Θ(c² log c)`, `Q/M=1+o(1)`. Entrambi `log(Q/G)` e `log Γ` sono `O(c² log c)`; `log R = 4d log(1+2/c)+O(c² log c)` e domina queste perdite per un fattore Θ(c²). Ne segue soglia `9/4+O(c^−2)`. Scegli `c=Θ(δ^−1/2)` con costante tale da ottenere margine ≥δ/2; per turno il margine è allora `Ω(c² log c)`. I fattori iniziali e l'errore additivo nella stima di `log(a_k+b_k)` costano `O(d log c)=O(c^5(log c)^2)`. Pertanto `k=O(c³ log c)` e

```
log v = O(c^7 (log c)^2) = O(δ^(−7/2) log²(1/δ)).
```

La stima è sufficiente per questa ricetta, non un lower bound sulle altre, né una comparazione stretta dei costanti con Shpilka. I round e la decomposizione finita restano esatti, con la stessa estensione/discesa del C09 nei campi piccoli. La precedente stima C09 δ^−4 resta valida per il round simmetrico; l'esponente asintotico in n è lo stesso.

## Griglia destra asimmetrica e certificati finiti

In C09 non serve imporre lo stesso lato alle griglie di etichetta e di destra. Basta `∏_j q_j≥M`, interpolare A a multigrado `(q_j−1)` e scegliere i monomi del destro entro `0≤v_j<t_j` su un unico strato. Le valutazioni diventano `β=∏_j(q_j+t_j−1)`. La prova per grado totale resta invariata, il rango `M³ Γ^(2k) J^6 (a_k+b_k−1)^(6d)` resta valido con `J=L G` calcolato sul box di lati t_j. Il caso `t_j=κ q_j` con κ costante non cambia i tassi O(.) precedenti; consente un utile tradeoff a dimensione finita. Nel limite euristico `q_j` grande e uguale, il puro costo di separazione per asse a esponente τ confronta `6 log(1+κ)−2τ log κ`, minimizzato da κ=τ/(3−τ); i termini di bordo, il grado e l'arrotondamento possono spostare l'ottimo.

Il programma `asymmetric_fmm_audit.py` cerca solo un campione di parametri e verifica a posteriori i migliori candidati con intervalli logaritmici **razionali** ottenuti dalla serie di artanh. Per τ=`5/2` un certificato è `c=7,d=1372,32 assi,κ=4,k=325`, `log₂ v≈668940.016`: margine positivo rigorosamente verificato per `5 log v−2 log upper_rank`. È un certificato dei parametri del bound, non un file con tutti i coefficienti del tensore né un risultato competitivo per matrici usuali. Gli altri righi usciti dallo script sono nel JSON associato.

**Confronto quantitativo circoscritto.** Il Teorema 1.2 di Shpilka TR26-281 sceglie `q=ceil(16/δ²)`, `S=O(q³)` e `log L=O(q)`; in §6.1 `N=O(S log L+S²)=O(q⁶)` e `log n≤2N³(S log 3+log L)=O(q²¹)`, quindi `O(δ^−42)` è una lettura conservativa del suo upper bound per *quella* istanziazione. Non è un lower bound su Shpilka né una confutazione di ottimizzazioni esistenti o future. Per la comparazione numerica a τ=`5/2`, la scansione `C-FMM-08-finite-parameter-audit.json` dà ~4,13 milioni di bit nel lato base del nostro confronto Bini C07 su griglia simmetrica; non è un confronto ottimizzato su entrambe le famiglie.

`targeted_asymmetric_fmm_audit.py` allarga la ricerca degli assi a campioni indicati dalla stima normale dello strato, poi verifica senza affidarsi a quella stima. Altri punti certificati:

| soglia | c | d | assi | κ | round | log₂ v (appross.) |
|---|---:|---:|---:|---:|---:|---:|
| 12/5 | 7 | 4704 | 64 | 4 | 334 | 2.363.837,10 |
| 23/10 | 7 | 50176 | 192 | 3 | 868 | 63.837.339,62 |

A τ=12/5 il candidato C08-Bini della scansione alla griglia simmetrica ha log₂ v≈47.976.942,09, circa 20× maggiore sulla scala logaritmica; non è il minimo possibile sulla classe delle costruzioni di bordo. Il grado dell'upper bound di teoria non è usato per certificare questi interi.
