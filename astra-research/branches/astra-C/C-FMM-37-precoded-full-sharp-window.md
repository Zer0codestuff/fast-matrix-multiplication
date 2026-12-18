# C-FMM-37 · Guardia a radici indipendenti con precodifica sinistra arbitraria

**Estensione reale di C36.** Siano `a≥2`, `d=a−1`, `s=a+b−1`, `m=b+T`. Nel problema di impacchettamento lineare esatto, la sorgente i produce il Full `L_i(A) E_i(B)`, dove L_i è una precodifica lineare arbitraria da F[z]_<a a F[z]_<a, ed E_i è una parte dell'encoder globale sul destro. Ci sono c sorgenti Full e f Full + g Mid bersaglio, g≥1, tutti con sinistro A e destri indipendenti. Eliminiamo le sorgenti identicamente nulle (i limiti in c si indeboliscono se si contano comunque). Poni `u_i=rank L_i≥1`, e `Δ=c(s+T)−(f+g)s`.

1. Se le L_i sono tutte invertibili, anche senza alcuna compatibilità con monomi, zeri o cambi di variabile, vale
   `Δ≥a−1`.
2. In generale vale `Δ≥min_i u_i−1`; vale inoltre, per ogni i singolare,
   `Δ≥s+T−(f+g)u_i` e `(c−1)(b+T)≥(f+g)b`.
3. Dunque la guardia C36 base è **senza ipotesi sulle L_i** quando `b+T≥(f+g−c+1)(a−1)`: se non sono tutte invertibili, il vincolo al punto singolare implica `Δ≥(b+T)−(f+g−c)(a−1)`. In particolare, per f=c+1,g=1, basta `b+T≥3(a−1)`; include il regime sottile in cui la costruzione C32 quasi raggiunge la guardia.

Questo non è la versione rafforzata al soffitto di C36: quella usa la stessa A letterale. Il caso con sorgenti Mid o non polynomial-product non è incluso.

## Lemma locale (una L_i, radici scelte indipendentemente)

Siano U,V spazi di polinomi fissi, con `dim U=u≥1` e `dim V=v`. La riduzione di V modulo il polinomio **generico** P in U ha rango almeno `min(v,u−1)`. Per u=1 è vuoto. Per u>1 imponiamo a P di annullarsi in t=u−1 indeterminate indipendenti x_1,...,x_t. Le valutazioni su U sono indipendenti: dopo j radici qualunque vettore non nullo nel kernel non può annullarsi identicamente nella radice nuova trascendente sul campo precedente. Rimane quindi una retta P, data da coefficienti in F(x_1,...,x_t). Essa è un punto proiettivo generico di U: dopo la normalizzazione, ciascuna x_j è algebrica sopra il sottocampo generato dai coefficienti di P, essendone una radice; questo sottocampo ha quindi grado di trascendenza t. Valutare V nelle medesime radici ha rango almeno min(v,t) con l'argomento iterato; queste valutazioni si fattorizzano per la riduzione modulo P. Per u=a, si potevano prendere direttamente d radici indipendenti. Nessuna ipotesi su caratteristica o cardinalità di F.

## Lemma globale senza accoppiare le radici fra sorgenti

Sia K il kernel fisso del decoder, `dim K=δ=c(s+T)−fs−gb=Δ+g d`. Per un qualsiasi ordine delle c componenti poniamo `K_i={k in K: k_1=...=k_(i−1)=0}`, e sia V_i la proiezione della componente i di K_i, di dimensione v_i. Allora sum v_i=δ. Sul campo dei coefficienti di A generica, consideriamo

```
Φ: K → ⊕_i F(A)[z]/(L_i(A)),  k ↦ (k_i mod L_i(A))_i.
```

Per ogni i, L_i(A) è un punto generico del proprio spazio immagine, per suriettività. Per il lemma locale, la mappa `V_i→F(A)[z]/(L_i(A))` ha rango ≥min(v_i,u_i−1). Scegli per ogni i tanti vettori in K_i con immagine locale indipendente. Il loro sistema di immagini globali è indipendente: il primo blocco di componenti per cui un coefficiente è non nullo vede zero da tutti i blocchi di indici successivi. Non serve imporre a tutte le L_i(A) radici indipendenti fra loro. Ne segue

```
rank Φ ≥ sum_i min(v_i,u_i−1).
```

L'encoder è iniettivo (concisione del bersaglio), e le moltiplicazioni sorgenti generiche sono iniettive. Perciò `ker Φ` contiene una copia dei g kernel Mid alla fetta generica A, dimensione g d. Allora

```
Δ ≥ rank Φ ≥ sum_i min(v_i,u_i−1) ≥ min(δ,min_i u_i−1).
```

Quest'ultimo minimo vale min_i u_i−1, perché δ≥g d≥d. Ottimizzare l'ordine delle componenti può aumentare il primo bound. In particolare con tutte L_i invertibili si ottiene d. Non si presume una struttura delle radici individuali.

## Controllo sfruttando una sorgente singolare

Fissa uno spazio non nullo H⊂ker L_i di dimensione t=a−u_i, e consenti A soltanto in H. Per ogni A non nulla il rango della fetta bersaglio è `(f+g)b`, mentre la capacità destra sorgente è al più `(c−1)m`. Questo prova il vincolo puntuale. Per il secondo vincolo, applichiamo C02 **ai tensori ridotti sugli spazi concisi**. Per un Full, la dimensione d'uscita su H è `r(H)=dim span(H·F[z]_<b)≥b+t−1`: prendi una base di H con gradi distinti e considera tutti i suoi shift di 0,…,b−1; le unioni di intervalli di gradi hanno almeno b+t−1 valori, e scegliendone uno per grado si hanno prodotti indipendenti. La dimensione d'ingresso destro è b. Per un Mid il destro ha dimensione r(H) perché la fetta Mid è la trasposta della Full dopo le due inversioni di coordinate (A invariata); l'uscita ha dimensione b. Il funzionale `X+Y−rank(fetta generica)` del bersaglio vale quindi (f+g)r(H). Per ogni sorgente Full che rimane, la forma destra è iniettiva alla fetta generica, perciò lo stesso funzionale è la sola uscita concisa, al più s+T. Sottraendo,

```
(c−1)(s+T) ≥ (f+g)(s−u_i)
Δ ≥ s+T−(f+g)u_i.
```

Il vincolo vale per ogni sottoinsieme J di fonti sostituendo `i` con `j=|J|` e `u_i` con `codim(∩_(i∈J) ker L_i)` se tale intersezione è non nulla. Si può usare il valore effettivo r(H) al posto di s−codim(H); se lo spazio H ha almeno due polinomi coprimi di grado d e b≥d, r(H)=s e la singolarità costa almeno s+T nello slack.

## Guardia universale tramite soppressione iterata

Il risultato seguente non richiede `m≥3d`, né limiti inferiori sui ranghi individuali. Definiamo

```
j_max = c−ceil((f+g)b/m).
```

Per una restrizione possibile j_max≥0, e a ogni A non nulla al più j_max sorgenti possono annullarsi: le rimanenti hanno rango al più m ciascuna e il bersaglio ha rango (f+g)b. Allora si ha la guardia incondizionata

```
               Δ ≥ ceil(a/(j_max+1))−1.
```

**Lemma sulla proiezione di K.** Per ogni sottoinsieme I di fonti con u_i≥Δ+2, la proiezione K_I di K sui loro output ha dimensione ≤Δ. Infatti, ordina I per primo nel lemma globale. La somma dei v_i per i∈I vale dim K_I. La somma dei min(v_i,u_i−1) per questi i è ≥min(dim K_I,Δ+1), mentre rank Φ≤Δ perché ker Φ contiene il kernel Mid di dimensione gd.

**Soppressione.** Supponi per assurdo `(j_max+1)(Δ+1)≤a−1`. Parti da H=F[z]_<a e J vuoto. Finché esiste una fonte i∉J con rank(L_i|H)≤Δ+1, sostituisci H con `H∩ker L_i` e aggiungi i a J. Ogni passo costa al più Δ+1 dimensioni. Il passo j_max+1 lascerebbe H non nullo ma spegnerebbe j_max+1 fonti, impossibile per il rango puntuale. Pertanto si termina con J di cardinalità ≤j_max, I complementare non vuoto, H di dimensione ≥Δ+2 (ogni fonte in I ha rango ≥Δ+2 su H). Le fonti vive in I avevano già u_i≥Δ+2 globalmente, quindi dim K_I≤Δ.

**I Mid diventano impossibili.** Sopra una fetta generica A∈H, ridurre K_I modulo le L_i(A), i∈I, è iniettivo: il lemma locale e la filtrazione applicati su H danno min(v_i,rank(L_i|H)−1)=v_i, perché tutti v_i≤dim K_I≤Δ. Se x appartiene al kernel Mid del bersaglio a tale A, l'uscita sorgente è in K e cade zero sulle fonti J; quindi la sua proiezione su I è in K_I e divisibile componente per componente, dunque nulla. Le L_i(A) in I non sono nulle, da cui E_i(x)=0.

I kernel Mid al variare delle A generiche in H generano tutti gli ingressi Mid. Per provarlo, il loro annullatore comune equivale, per trasposizione, all'intersezione degli spazi `A·F[z]_<b`. Prendi due polinomi indipendenti P,Q in H, rimuovi il loro gcd e considera la matita P+tQ sul campo infinito/algebricamente chiuso; i fattori mobili sono coprimi a coppie (eccetto al più un parametro dove diventa costante). L'intersezione è zero: un polinomio non nullo non ha infiniti fattori coprimi. L'argomento vale su qualunque aperto denso di H scegliendo P,Q con la matita non interamente nell'eccezione del generico. Dunque E_i è nullo su ogni ingresso Mid per tutte i∈I. Su H le sorgenti in J sono nulle; il bersaglio Mid dovrebbe quindi essere zero per ogni A∈H, contraddizione.

**Costante nel bilanciato.** Per f=c+1,g=1 si ha `j_max=floor((cT−2b)/(b+T))` e `cT=2(a+b−1)+Δ`. Per a=b≥3, se Δ≤a+1, allora

```
j_max = floor((2(a−1)+Δ)/(a+T)) ≤ 2
```

(per T≥1, come già necessario per C01). Altrimenti Δ>a+1 e il nuovo bound è banale. Per tutte le precodifiche lineari, anche singolari, ne segue quindi `cT≥4a−2+ceil(a/3)−1` nel quadrato locale a=b. Invece con precodifiche tutte invertibili si ha `cT≥5a−3`. Non si dichiara che il lower bound universale sia raggiungibile, né che indichi una frontiera di ω.
