# FMM-F57. Ostruzione modulo 4 indipendente dalla decomposizione locale

Sia \(T=\sum_{i=1}^{47} A_i\otimes B_i\otimes C_i\) un rank47 per il tensore 4×4 **modulo 2**; per \(\bar T,\bar x_i\) usiamo i lift interi nativi con coefficienti 0/1 e definiamo
\[
  R=\frac{\sum_i \bar x_i-\bar T}{2}\pmod 2.
\]
Per un insieme di indici sostituito \(J\), \(U_A,U_B,U_C\) sono gli span dei fattori nativi dei rimossi, e \(D_{\bar J}\) è l'immagine del Jacobiano binario dei prodotti fissi. Sia
\[
  K=(A\otimes U_B\otimes U_C)+(U_A\otimes B\otimes U_C)+(U_A\otimes U_B\otimes C).
\]

**Teorema.** Qualunque lift modulo 4 che mantenga i prodotti vecchi fuori \(J\) **modulo 2** e aggiunga prodotti che modulo 2 sono tutti nonzero e hanno tutti i fattori nei tre supporti nativi deve soddisfare
\[
  R\in D_{\bar J}+K.
\]
Non serve conoscere alcun nuovo dyad. Nella stessa affermazione si possono sostituire i \(U\) con qualunque loro allargamento fissato. L'asserto non consente invece di bloccare senza ulteriori ragioni gate invisibili modulo 2 con due fattori arbitrari.

Dimostrazione: scegliamo una base adattata ai \(U\) per ogni modo sopra \(\mathbb F_2\), e solleviamo il cambio di base a una matrice intera invertibile modulo 4 (basta qualunque lift 0/1 di determinante dispari). Nei coefficienti con **almeno due indici esterni**, ognuno dei prodotti rimossi trasformati è multiplo di quattro, perché due dei fattori coordinate sono pari. Anche ogni nuovo prodotto conciso ha la stessa proprietà. Pertanto solo le perturbazioni pari dei fattori dei prodotti fissi possono cancellare \(R\) in quelle coordinate. Dividendo per due si ottiene il Jacobiano binario ristretto al quoziente per \(K\). La trasformazione di \(R\), già diviso per due, è semplicemente binaria e non richiede trasportare interi lunghi. Non si presume che i fattori fissi fuori \(J\) siano fissati sulla quarta classe; tutti i loro bit alti sono liberi nel Jacobiano.

Due implementazioni indipendenti in class-seeds/arbitrary-single: local_outer_mod4_obstruction.py cambia base e tronca; local_outer_mod4_regression.py costruisce direttamente lo span pieno \(D_{\bar J}+K\) nelle 4096 coordinate. Il campione iniziale casuale di 100 maschere AT47 a nove rimozioni blocca 55 con questo solo criterio; il censimento di tutte le 9.045 maschere senza marginale almeno otto è in esecuzione. Un esito non bloccato non produce un lift; soddisfa solo queste equazioni necessarie.

## Primi casi n=9 chiusi

Le forme locali 19, 48, 60 (24+6=30 maschere AT47) hanno rango binario esattamente nove e una sola decomposizione minima, verificata con quote dyadiche 0,1,2 e, dove necessario (48), 3. Pertanto un rank10 locale non conciso o con dyad dipendenti in qualche modo è uno split, via la stessa proiezione/sostituzione di F56. Per le 30 maschere il test \(R\notin D_{\bar J}+K\) è negativo anche per tutte le sostituzioni concise, senza dover enumerare quota quattro del tipo 48. Una riduzione di soli nove addendi locali è la vecchia per unicità (l'unico gate invisibile globale è già trattato da F41). Quindi queste trenta maschere sono del tutto chiuse.

Il censimento esatto classifica le 9.045 maschere in **307 tipi**. Il verificatore deep_local_min.cpp + deep_n9_fast_min.py dimostra che **tutti i 306 tipi con marginale massima sette hanno rango nove e unica decomposizione minima**, la nativa; il tipo 48 (tutte e tre le marginali 6) è anch'esso rango nove unico via quota tre. Per i non-concisi o dipendenti vale dunque in tutti i 307 tipi lo stesso argomento F56. Le verifiche dirette dello span pieno e quelle proiettate concordano su 40/40 maschere (27 bloccate e 13 non bloccate).

### Taglio aggiuntivo sulle fette con un solo indice esterno

Condizioniamo le variabili del Jacobiano dei prodotti fissi ad annullare le coordinate con almeno due indici esterni. Per un modo \(m\), le coordinate con indice esterno solo in \(m\) formano \(d_m=16-r_m\) matrici \(U_{a}\otimes U_b\). Sottraiamo il contributo noto dei prodotti rimossi trasformati: al singolo fattore esterno pari si prende il mezzo modulo 2. Nel quoziente per lo span delle fette native (dimensione \(r_m\)), il rango del fascio affine rimanente deve essere al più \(10-r_m\), perché le correzioni dei nuovi prodotti concise sono contenute nel loro pairspan, che ha dimensione al più 10. Per ogni combinazione delle \(d_m\) righe, la possibilità di annullarle si decide con algebra lineare esatta. L'insieme dei vettori annullabili deve contenere un sottospazio di dimensione almeno \(d_m-10+r_m=6\). La verifica esplicita di cardinalità e chiusura additiva in local_outer_one_mod4.py dà un filtro esatto, benché non sufficiente; nel primo test di 12 superstiti ne elimina uno.

### Censimento completo del taglio doppio e simmetrie

Sulle 9.045 maschere AT47 a nove rimozioni, **5.370** sono impossibili modulo4 dal taglio doppio; 3.675 superano solo questo filtro. Tutti i 9.045 casi sono stati verificati direttamente, non per campionamento, e i 5.370 sono esclusioni effettive grazie all'unicità minima in ognuno dei 307 tipi. Tra le 3.675 maschere superstiti, 203 tipi hanno almeno un superstite; i tipi 134 e 137 hanno già certificati negativi binari in quota tre e chiudono altre 216 maschere. I due conteggi non sono sommati due volte.

Le dodici isotopie dello stabilizzatore del centro AT47, già certificate come isotopie dell'intero tensore, permutano le 9.045 maschere in 803 orbite e le 3.675 superstiti in 334 orbite. Si sollevano a veri cambi di base modulo 4 usando le matrici 4×4 invertibili di determinante dispari nelle isotopie standard, e non sono una supposizione di invarianza della liftabilità per flip binario. Il filtro doppio è intrinseco al quoziente per \(K\). Una volta imposto vanishing nelle due coordinate esterne, anche il singolo-esterno è intrinseco sul graduato dei tre supporti: i cambi di base che preservano i supporti mandano ogni matrice di slice nel corrispondente quoziente per il fascio nativo e rispettano dimensioni e sottospazi-kernel. Questo giustifica il riutilizzo orbitale del test con un esterno. Il controllo a un esterno è passato in 12 prove positive indipendenti, lasciando fissi modulo2 40 fattori nativi di uno schema intero esatto a 49 e trattando i restanti nove come nuovo blocco conciso.

### Vincoli simultanei di kernel

Si può rafforzare il taglio a un esterno: non basta che ogni vettore di un sottospazio-kernel sia annullabile con _qualche_ correzione vecchia; una sola correzione deve annullare tutti i suoi vettori. local_outer_joint_mod4.py scorre le basi canoniche a pivot crescenti dei candidati di dimensione sei (su una direzione nuova si fissano a zero i pivot già usati) e aggiunge esattamente le equazioni lineari di annullamento della nuova riga. Una contraddizione elimina tutto il ramo. Un limite operativo di 80.000 nodi è dichiarato: se raggiunto, non dà alcuna esclusione. Sei controlli rappresentativi ricavati dallo schema intero rango49 sono passati anche con il vincolo simultaneo. Il giornale class-seeds/arbitrary-single conserva un checkpoint per ciascuna orbita, recuperabile dopo disconnessione.

Il taglio singolo/simultaneo ha trattato in modo completo tutti i 334 rappresentanti d'orbita dei 3.675 superstiti. Risultato: altri **591** blocchi a mod4 (120 per cardinalità, 423 per mancanza di un kernel lineare, 12 per spazio di colonne fisso, 36 per impossibilità simultanea). Nessun rappresentante ha superato il limite operativo di ricerca. Al checkpoint, dopo anche i due tipi chiusi in binario senza sovrapposizione ai filtri, restano **2.868** maschere (176 tipi) delle 9.045 profonde. Gli esiti non bloccati sono necessari ma non sufficienti: i primi candidati campionati soddisfano talvolta le condizioni simultanee in tutti e tre i modi, mentre un tentativo costruttivo su 18.330 pairspan di questo genere non ha prodotto un nuovo schema binario48 (15 basi/superframe molto capienti rimasero troncate e il campione scelto non è esaustivo).
