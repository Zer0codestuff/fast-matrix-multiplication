# Costruzione lineare uniforme per E12: 7r + 196d² + 909d + 22.096

Sia `m=d−6`, `d≥13`, e `r=R_LITA(2d)−39d−18`, il rango superiore parametrico E12 di Astra E per `⟨2d−5,2d,2d⟩` su Q. Il suo stesso schema ammette un circuito in base standard con al massimo **r prodotti bilineari e 7r+196d²+909d+22.096 operazioni lineari**. Un'operazione lineare è un'addizione/sottrazione o una scalatura razionale nonunitaria; segno, riordino, alias e costanti compilate sono gratuiti. Le scale dei prodotti sono incluse; non è una stima del runtime o della crescita in bit. Questa è una **costruzione uniforme**, non un fit sugli esempi d13/d25 e non una rivendicazione di nuovo rango.

## 1. Cinque riempimenti, ognuno O(d²)

E11 ottiene le forme tagliate sostituendo una riga/colonna libera con una mappa lineare invariante per `S_m` e restringendo l'altra gamba, cinque volte. Come programma di valutazione, si parte dalle coordinate finali e si ricostruiscono le coordinate originali in ordine inverso: posizione eliminata sul lato ristretto = zero (alias), sul lato libero = riga/colonna riempita. Questo realizza esattamente il coefficiente obliquo di E11; non serve rifare a runtime le inverse simboliche.

Ogni asse ha 12 posizioni di colore/vertice fisso e due colori per ognuno degli m vertici mobili. Eventuali posizioni fisse già eliminate si trattano come zero, quindi il conteggio seguente sovrastima. Per un coefficiente di riempimento con indice d'uscita **fisso**, ci sono al massimo **200 aggregati**: 144 coordinate fisso-fisso, 24 somme fisso-mobile, 24 mobile-fisso, e 8 somme diagonali/fuori diagonale nei quattro blocchi di colore mobile-mobile. Un'uscita fissa è una combinazione di tali aggregati, ≤199 add/sub e ≤200 scale.

Per l'uscita di colore a centrata sul vertice mobile i, una coordinata fissa verso j mobile ha coefficiente α se j=i e β altrimenti; si scrive `β·sommatoria + (α−β)·x_i`. In ciascun blocco mobile-mobile, se i cinque coefficienti sono `a` sul punto ii, `b` sulla diagonale fuori da i, `c` sulla riga i fuori diagonale, `d` sulla colonna i fuori diagonale e `e` sul resto fuori diagonale, il contributo è esattamente

```
b·Diagonale + e·FuoriDiag
+ (a−b)·x_ii + (c−e)·RigaFuoriDiag_i + (d−e)·ColonnaFuoriDiag_i.
```

La parte globale è la stessa per tutti gli i del colore, dunque si calcola una volta. Rimangono **60 segnali locali** per uscita, 48 nei blocchi misti e 12 nei quattro blocchi mobili. La somma con la parte globale paga ≤60 add/sub +60 scale per uscita. Le precomputazioni pagano `48(m−1)` addizioni per i blocchi misti e `4[2m(m−2)+2(m−1)]` per i quattro blocchi mobili (righe e colonne fuori diagonale, poi diagonale globale e fuori-diagonale globale usando le somme di riga). Perfino calcolando tutti e 12 i risultati fissi e ambedue le basi globali, il costo di un fill è al massimo

`(8m²+40m−56) + 14·399 + 2m·120 = 8m²+280m+5.530`.

Questo passaggio usa solo l'equivarianza provata in E11, anche quando i coefficienti sono razionali non costanti in m.

## 2. Basi e LITA pinning: al massimo 6R più termini quadratici

Dopo il ripristino degli ingressi, la trasformazione della matrice per ogni gamba è P·M·Qᵗ con P,Q di `construct.basis(d)`. Applicare P o Q a una colonna/vettore costa ≤3d−2 addizioni: S cambia solo l'ultima coordinata con una somma, T aggiunge l'ultima alle altre, e una somma di lunghezza d unisce i due blocchi. Sull'intera matrice: ≤12d²−8d addizioni per gamba.

Per ogni gamba, dopo la base si memorizzano gli ingressi con segno e sintetici X, quindi `g,ρ,C`, tutte le `Y`, righe/colonne pesate, `H`, e `u_i`. Conti lineari (somme e scale insieme), nello stesso ordine: `8d²+2d`, `6d+7`, `6(d+1)²`, `4d(d+1)+4(d+1)`, `4(d+1)²`, `d`. In particolare, le X di frontiera di uno stesso colore condividono la somma di 2d valori; il centro è la somma dei 2d aggregati di riga, con una divisione. Includendo la base, la preparazione complessiva delle tre gambe costa ≤`102d²+87d+63`.

- Ogni forma trilineare di triangolo, cubo o triangolo di bordo è una somma con segno di tre Y: due addizioni per gamba. Il peso di un triangolo con il vertice sintetico può essere spostato al prodotto. Per triangoli con soli vertici reali i pesi naturali sono ±1.
- Per ciascun arco orientato, la stessa famiglia di 12 forme è usata ciclicamente nelle tre gambe. Per gamba, i gruppi di tre costano al massimo 5, 6, 5, 4 operazioni rispettivamente, dopo alias `−c−d`/`c+d`, `a+c`/`−a−c` e riuso di `pi`. Totale ≤20 invece di 24. Sull'unico arco eccezionale con solo sei prodotti, questo conto paga al massimo 8 operazioni in più di 2 per forma.
- Per ogni vertice di bordo, si condividono le 7 correzioni di segno/d, le 4 correzioni dei valori H e `tail` (6 operazioni oltre a `u_i` già pronto). Gli otto gruppi di tre costano ≤3,5,4,5,6,5,11,9 operazioni; le due forme extra costano 3. Gli invarianti `line`, `line/2`, `3g` e le due correzioni dello speciale diagonale costano ≤10 complessivamente per gamba. Totale ≤68d+10 a gamba. Al centro la formula esplicita, condividendo `h·z`, `u`, `base`, `delta` e `total`, costa ≤40 a gamba.

Dunque la parte termini parte da 6R, due operazioni per gamba e termine, con eccedenza totale ≤`48d+114` per arco eccezionale, bordo e centro. `R=R_LITA(2d)=16 C(d+1,3)+12d(d−1)+26d+10−6`. Si possono valutare i vecchi segnali delle forme eliminate e potare dopo: la stima consente comunque tutto R. I pesi presenti nella formula sorgente si pagano soltanto su triangoli sintetici (`16 C(d,2)`), bordo (26d) e centro (10), dando ≤`8d²+18d+10` scale di prodotto. Le scale di `2` già previste nelle formule degli archi restano nel circuito pre-prodotto.

## 3. E12: gli aggiornamenti cubici non costano al cubo

Dai tag del certificato E12, le due relazioni lunghe hanno, per gradi 0,1,2 nei nomi mobili, istogrammi (227,104,10) e (148,138,36). La prima non ha tag cubici. Poiché i pivot hanno solo vertici fissi, gli aggiornamenti rimanenti possono condividere il segnale del pivot. Ci sono al massimo `375+242m+46m(m−1)` somme per i tag noncubici, più due fusioni fisse. La prima relazione modifica soltanto la gamba 2, le fusioni la gamba 1 e la seconda la gamba 0: nessuna richiede un pivot già modificato nella medesima gamba.

La seconda relazione ha **esattamente quattro** tag cubici con tutti e tre i vertici mobili: triangle e triangle_cube nelle due versioni di segno. Il codice simbolico fissa il segno totale in gamba 0. Scrivendo P per il pivot fisso già pronto, in gauge naturale entrambi i `triangle` diventano `f−P` ed entrambi i `triangle_cube` diventano `f+P`. Si costruiscono quattro tabelle shiftate, ciascuna con al massimo `m(m−1)` coppie: l'operando giusto tra `Y₂−P`, `Y₁−P`, `Y₀+P`, `Y₃+P` sostituisce **una** delle tre Y della formula. Così ciascuna forma cubica conserva le sue due addizioni, senza scala extra sul prodotto. Per un cubo ciclico è irrilevante quale degli archi riceva la costante, purché esattamente uno.

Fuori dal caso cubico, si può mantenere la gauge naturale e compensare sul coefficiente con cui si aggiunge il pivot. I 6 coefficienti distinti della prima relazione operano nella gamba senza pesi assorbiti. Nella seconda, i 16 coefficienti distinti possono essere divisi al più per cinque moduli diversi di gauge (1,t,2t,t(t+1),t³/8), a segno gratuito. Quindi **≤86** scalature per tutti i multipli del pivot. Il pivot è un arco standard; le fusioni a coefficiente −1 sono nella gamba 1. Non si aggiungono classi di pesi di prodotto fuori da quelle già contate.

## 4. Budget e crossover

Sommiamo `6R`, le preparazioni, le eccedenze, i cinque fill, gli aggiornamenti e i pesi. Nella mappa d'uscita si usa la trasposizione del terzo circuito: cambia il numero di addizioni di `r−(2d−5)2d` (prima si potano i rami morti; la non degenerazione del tensore garantisce che ogni ingresso fisico della terza gamba sia presente). Il numero di scale non cambia. Sostituendo `R=r+39d+18`, si ottiene precisamente la stima dichiarata.

Come confronto aritmetico, con ogni foglia `b×b` valutata classicamente, la quantità `(m_dim·n·p−r)(2b−1)−(c−m_dim·p(n−1))` è positiva già per **d≥78 se b=2**, **d≥32 se b=3**, **d≥23 se b=4**, **d≥19 se b=5**, con `m_dim=2d−5`, `n=p=2d`. La verifica usa il polinomio esatto e le differenze finite positive, non campioni ad alta dimensione. È un upper bound deliberatamente prudente, ad esempio non pretende di battere i compilati a parametro piccolo del ramo B.

`python3 -B e12_parametric_cost.py` controlla gli istogrammi, la formula dei costi, e il crossover in aritmetica esatta. Esegue anche un replay del fattore di riempimento su 102 uscite costruite da mappe equivarianti razionali; quelle prove verificano l'implementazione della formula, mentre l'identità di aggregazione sopra vale per ogni m. Le cifre e i test sono in `E12-PARAMETRIC-LINEAR-BOUND.json`.
