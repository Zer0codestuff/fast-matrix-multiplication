# C-FMM-49 · Ostruzione esatta per togliere il singleton di Laderman conservando il Klein

Questo è un **teorema sul modello d'orbite denso**, non un test di supporto come C46. Sul tensore MM3 usa la simmetria interna V4 agendo sui tre spazi-vertice 3D con caratteri di dimensioni (2,1): il piano di ogni vertice ha carattere 0 e le tre rette hanno i tre caratteri non nulli distinti α,β,γ. **Non esiste alcuna decomposizione di rango 22 con quattro orbite di taglia 4 e tre orbite di taglia 2** per questa azione, anche con tutti i coefficienti permessi densi e complessi. Non si dimostra che nessun altro profilo di rango 22 esista o che MM3 abbia rango 23 sopra Q.

Contesto: un audit esatto di Laderman ritrova il V4 interno, implementato scambiando coordinate su due dei tre vertici, e la firma `4+4+4+4+2+2+2+1`. Il singleton è il termine M19. L'identità [Laderman](https://scispace.com/pdf/a-noncommutative-algorithm-for-multiplying-3-times-3-4ppkytcn0s.pdf) non è nuova; il teorema esclude ogni riottimizzazione che elimini il singleton **senza cambiare la firma delle altre orbite**. La base numerica che tentava di farlo resta solo controllo.

## Modello dei gradi

Nel fattore X da vertice A a B le coordinate (riga,colonna) hanno grado somma dei caratteri dei due vertici; analogamente Y:B→C, Z:C→A. Il blocco (0,0,0) è MM2 sulle tre parti di dimensione 2. Ogni orbita semplice contribuisce al più un termine a tale blocco, perché i coniugati hanno la stessa proiezione sui gradi 0. Con sette orbite e rango MM2 pari a 7, tutte e sette hanno una proiezione non nulla e formano una decomposizione esatta di rango 7. Per [de Groote](https://www.sciencedirect.com/science/article/pii/0304397578900452), dopo cambi di basi sui tre piani e una permutazione/rescalatura, sono precisamente i sette termini di Strassen (si possono anche permutare i ruoli e trasporre; la proprietà di rango sotto resta simmetrica). I cambi agiscono negli spazi di carattere 0 e non alterano gli altri gradi o le loro dimensioni.

Ogni orbita di taglia 2, stabilizzata da un sottogruppo di ordine 2, ha i suoi gradi in ciascun fattore in un coset della stessa retta di caratteri {0,a}. Poiché ogni fattore ha proiezione 0-grado non nulla, il coset è la retta stessa in tutti e tre i fattori. Quindi contribuisce a un solo grado nonzero a, oltre allo zero. Le orbite di taglia 4 sono libere.

## Vincolo su un grado nonzero

Prendi a=β (il carattere della retta di B); gli altri sono duali/ciclici. In X_a e Y_a ci sono due variabili per ciascun fattore, le frecce fra la retta B e i piani A,C. In Z_a c'è una sola variabile, la freccia fra la retta C e quella A. Scrivi (x_s,y_s,z_s)∈F²×F²×F per i fattori di grado a di un seme attivo s, e (A_s,B_s,C_s) per i fattori 0-grado. Assorbi i fattori 2/4 di orbita nelle normalizzazioni; non incidono su rango o nullità.

- Il pattern (a,a,0) è il prodotto esterno 2×1 per 1×2 con quattro uscite, quindi i proiettati `x_s⊗y_s` devono generare uno spazio di dimensione 4.
- I pattern (0,a,a) e (a,0,a) sono nulli. Quindi `Σ_s A_s⊗(y_s z_s)=0` e `Σ_s B_s⊗(x_s z_s)=0`.
- Il pattern (α,γ,β) ha la variabile scalare Z_a e un accoppiamento di rango 2 sul piano B tra i due altri fattori. Nessuna orbita taglia 2, con soli gradi 0 e a unico, partecipa a tre gradi distinti non nulli. Dunque z_s≠0 su almeno **due** orbite (libere) attive.

Se ci sono r≤4 semi attivi, impossibile: se r<4 già il primo pattern esclude; se r=4, le matrici di colonne A_s,B_s hanno rango almeno 3 per il conto Strassen sotto. I due vincoli nulli obbligano rispettivamente y_s e x_s a una direzione comune (eventualmente zero) sui semi con z_s≠0, perché ognuno dei due kernel di colonne ha dimensione ≤1. Con almeno due semi di questi, gli x_s⊗y_s generano al più 1+(4−2)=3 direzioni. **Ogni grado a ha quindi almeno una orbita taglia 2**, e con tre taglia 2 sono esattamente una per grado. Risultano 5 semi attivi per a.

Con r=5, se A_s,B_s hanno entrambi rango 4:
- se z_s è non nullo su almeno 3 semi, si ha la stessa direzione comune nei due fattori, e al più 1+(5−3)=3 direzioni;
- se z_s è non nullo esattamente su 2 semi, ogni coppia di colonne Strassen è indipendente. I pattern nulli danno quindi x_s=y_s=0 su quei due, lasciando al più 3 direzioni;
- meno di 2 è già escluso dal pattern di rango 2.
Per ogni grado la selezione dei 5 termini Strassen attivi deve dunque essere eccezionale: le colonne 0-grado hanno rango ≤3 in **almeno uno** dei due fattori vettoriali.

## Il grafo delle eccezioni non ha triangoli

Per i sette termini usuali di Strassen, l'audit verifica che:
1. ogni coppia di colonne in ciascun fattore è indipendente;
2. ogni insieme di quattro ha rango ≥3;
3. gli insiemi di cinque con rango <4 in almeno un fattore sono descritti dai loro **due omessi**, che formano il grafo bipartito completo fra {M2,M3,M7} e {M4,M5,M6} (M1 è isolato).

Il grafo è invariante a cambi di base, scalature e permutazioni di termini, e anche all'aggregazione sui tre fattori. I tre insiemi attivi da cinque differiscono solo nell'orbita taglia 2 ammessa: i due omessi, via via, sono le tre coppie tra i tre termini di Strassen corrispondenti alle tre orbite taglia 2. Per essere tutti eccezionali servirebbe un triangolo nel grafo bipartito, impossibile.

**Audit primario locale.** `python3 fmm_laderman_internal.py` verifica le 729 entrate di Laderman e ricerca esattamente i suoi cambi interni compatibili con le rette dei fattori di rango uno; output `C-FMM-49-laderman-internal-audit.txt`. `python3 fmm_v4_strassen_obstruction.py` riconta le tre proprietà del grafo con ranghi esatti; output `C-FMM-49-strassen-complement-audit.txt`. `fmm_v4_laderman_search.py` ha 189 equazioni con la gradazione Klein, calibrate sulla decomposizione esatta; il drop del singleton non riesce numericamente (il teorema spiega il limite per questa firma). Prossima possibilità genuina: cambiare la firma delle orbite, rompere la simmetria Klein o permettere altri semi fuori dal modello.
