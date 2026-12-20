# C784 · Singleton P a un asse misto: surplus di rango lungo un lato interno raw Q spento

Contesto piccolo Q ripetuto eccezione+cubo, P singleton (C644), `dim(U_P∩R*)=1` (un solo asse esterno congiunto, nonzero sia su X sia su Y). Se esistesse **n∈K∩R oppure n∈L∩R** nonzero annullato da tutto il raw Q, contraddizione. Questa estende C779, che richiedeva K∩L, usando il pencil di slice anziché il trilineare con due n.

Poiché almeno una gamba ordinaria su n è zero, la traccia cubica n³ viene soltanto dalla singleton P. Il vero è zero e le tre raw centrate hanno somma zero. Non possono essere tutte zero (covariante fisica di n dalla condizione K o L), dunque valgono `(0,t,−t)` in un ordine ciclico, t≠0. Normalizza il peso singleton Γ_P=2. Si ha `tr(n²)=−2t²/3`, quindi autovalori di n ±ν con ν²=−t²/3. Sulla base raw f₁,f₂ (f₃=−f₁−f₂) la slice singleton su P è `(2/3)[[-1,1],[-2,−1]]`, e su n è `(2t/3)[[-1,−1],[-1,0]]`. Il puro covettore interno del piano U_P, perché siamo in K o L, è rispettivamente H_P(n,·) in direzione `(2,1)` o H_P(·,n) in direzione `(1,−1)`.

Considera il pencil fisico lungo z=n−aP e sottrai la correzione raw. Il nodo Q muore su z per ipotesi e normalizzazione centrale. Il raw singleton vale a scala 2/3

```
M_a = [[a−t, −a−t], [2a−t, a]],    det M_a=3a²−t².
```

Scegli `a=t/√3` (qualunque dei due segni funziona). M_a è rango1. La sua riga1 e colonna1 non sono in nessuna delle due rette interne possibili: i determinanti con (2,1) sono −3a−t e 3a−t; con (1,−1) sono −2t e 3a−2t, tutti nonzero in quella scelta. Quindi **le due gambe della sua dyade hanno entrambe parte esterna nonzero su X e su Y**, dato che U_P ha proiezione esterna congiunta rank1 mista. In particolare la gamba sinistra non è nel supporto sinistro fisico R*+X*, e la destra non è nel supporto destro R*+Y*.

La slice fisica `β_{n−aP}` ha rango5, poiché a nonzero e a diverso da ±ν (asse R interno: su n autocoifficiente a nonzero, sui due fuori diagonali coefficienti ±ν−a nonzero; sulle gambe X×Y il valore Mat₂ n−aP è invertibile). Sottrargli una dyade con entrambi i supporti esterni fa rango **6** (somma di righe e colonne indipendenti). Tuttavia la parte ordinaria nella stessa contrazione z∈F+R è composta di 5 cicli; se z è interno e non solo F, le altre due rotazioni di ogni ordinaria possono contribuire! **Attenzione:** la stima rank≤5 per S_z è valida soltanto se *entrambe* le a_i(n),b_i(n) sono zero, cioè n∈K∩L. Per unlaterale non possiamo concludere qui. Il calcolo fornisce comunque una seconda proof di C779 per n comune, non una chiusura dell'unilaterale. Mantieni il vincolo algebrico: in un laterale, la slice raddoppiata rank6 deve venire da almeno una rotazione con n nella gamba a/b; questa è precisamente quella che non scompare.
