# C-FMM-147 · Cinque orbite cicliche: classificazione completa delle attivazioni di traccia del wedge

In una formula ciclica esterna rank22 con cinque orbite noncubiche e sette cubi, sulla classe split caratteristica zero (o algebricamente chiusa, caratteristica ≠2,3 con il lemma C100), ci sono soltanto due configurazioni necessarie:

1. **Un wedge nullo:** gli altri quattro wedge sono il template tetraedrale C102, tutti a traccia zero. L'orbita con wedge nullo ha supporto di dimensione2, contribuisce rango2 alla slice centrale e il suo piano è il complemento ortogonale del sottospazio delle sette forme cubiche (identificando con il pairing di traccia).
2. **Cinque wedge nonnulli:** precisamente due supporti hanno traccia nonzero. Condividono lo stesso piano traceless e, sommandone i due wedge, si ottiene un singolo wedge traceless nonzero. Questi due wedge sono quindi una scissione di **uno** dei quattro slot del template tetraedrale C102; i tre altri slot sono traceless e invariati.

Nessun'affermazione di fattibilità o limite di rango globale.

## Prova per cinque wedge nonzero

Sia V lo spazio traceless dimensione8, e omega la forma Cartan. Un supporto attivo in traccia si scrive `w_i=t_i∧d_i`, con tr(t_i)=1 e `d_i∈Λ²V` semplice nonzero. La contrazione globale con I impone Σ d_i=0. Sia m il numero di supporti attivi e D lo span dei loro piani `supp(d_i)`. Vale dim D≤m: espressi d_i=u_i∧v_i, la condizione Σd_i=0 dice che la trasposta della matrice con le 2m colonne u_i,v_i ha immagine isotropa per la forma simplettica standard nondegenere, quindi dimensione al più m. Inoltre span(d_1,...,d_m) ha dimensione al più m−1.

Per x∈E=ann(D) nella traceless, la contrazione delle orbite attive vale Σ t_i(x)d_i. La sua immagine giace in Λ²D e il rango di questa mappa in x è al più m−1.
- m=1 impossibile perché d_1≠0.
- m=2: sono d_1=−d_2, e dunque i piani coincidono; la somma è `(t_1−t_2)∧d_1`, traceless. Non può essere zero, altrimenti omega avrebbe solo tre wedge decomponibili, contro C100. I quattro wedge risultanti sono C102.
- m=3: dim E≥5 e l'immagine attiva ha rango al più2; un kernel K di dimensione≥3 contiene solo contrazioni ricavate dai due rimanenti wedge traceless. Ogni contrazione su K ha rango≤4; per C100, K deve essere un 3-spazio di compressione massimale proiettata (il massimo possibile), e i suoi bracket con tutta sl₃ generano sl₃. Ma tutte le immagini di contrazione stanno nella somma dei supporti dei due wedge inattivi, dimensione≤6: contraddizione.
- m=4: dim E≥4, immagine attiva di rango≤3. Un x nonzero nel kernel ha contrazione fornita da un solo wedge inattivo, quindi di rango≤2: impossibile per omega.
- m=5: dim E≥3 e tutte le contrazioni di E sono in Λ²D con dim D≤5, quindi hanno rango≤4. Anche E deve essere una compressione massimale e le sue immagini generano sl₃, incompatibile con D di dimensione≤5.
- m=0 è possibile a livello wedge astratto, ma non per il tensore: la slice al centro sarebbe fornita da soli sette cubi e ha rango9.

## Un wedge nullo

Non possono esserci due wedge nulli perché omega richiede quattro wedge nonnulli. I quattro nonnulli sono traceless per C100. Il quinto slot ha tre fattori dipendenti, supporto almeno2 (altrimenti non è una vera orbita noncubica), e slice centrale di rango≤2. Poiché i sette cubi devono raggiungere rango9 con tale slice, entrambi i contributi hanno rango esatto 7 e 2. La correzione di rango2 rispetto al pairing invertibile deve essere un proiettore onto la propria immagine: la nullità del residuo è il rango massimo della correzione. Pertanto il piano è nondegenere per la traccia duale e il supporto dei sette cubi ne è il complemento ortogonale. Se le tre direzioni del quinto slot sono tutte distinte su C, la cubica binaria corrispondente ha tre fattori distinti e rank simmetrico2 su C (PGL₂ manda le tre radici a quelle di x³+y³); allora qualsiasi esempio avrebbe addirittura rank≤21 su C. Il sottocaso con due fattori proporzionali resta distinto.
