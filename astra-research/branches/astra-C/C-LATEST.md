# Ramo C · ripresa locale (FMM)

Vincoli: scrivere solo in questo ramo sul Mac. Nessun upload, Flywheel, utente o delega. Dopo salvataggio e conferma al parent, continuare. Collatz sospeso.

- C62: rango equivarante minimo 23 certificato per lo specifico Klein interno di Laderman; non una soglia generale.
- C65: tenendo una sola involuzione (vertice A neutro, B e C divisi 2+1), firma 11 coppie esclusa; 10+2 richiede dodici proiettati 000, span esterno di dimensione11, e unica relazione t sulla coordinata Y dispari-dispari. Togliendo un termo attivo di t si ha HK ottimo 11. Il prodotto scalare dispari richiede almeno tre **coppie** attive in t.
- C67–C72: classificate e completamente escluse le estensioni 10+2 dei tre HK11 originali, tramite sezioni di Segre, tagli duali algebrici e diritti di specializzazione. Raggio complesso, non solo razionale. C72 generalizza a tutti i dizionari con span esterno split diretto Strassen+dot. Certificato dei tre lati di Strassen in C72-Strassen-all-three-Segre.json (7 punti ciascuno).
- C74: 36 span HK11 distinti in coordinate via shear sul fattore centrale, 1.296 chart, tutti i 3.564 scheletri di estensione 10+2 esclusi a ogni rapporto complesso.
- C75/C76: lo split diretto è escluso anche per 9+4, anche con una coppia inattiva sul 000 (automaticamente al massimo una); 8+6 escluso con al massimo una coppia inattiva. Per meno coppie vale con tutte attive. Il lemma misto impone almeno 5 coppie coinvolte sul piano Strassen e 4 sulla retta dot. Il singolo ponte viene trattato con saturazione + indipendenza dispari. Parent informato fino a C78.
- C78: 85 ulteriori seme HK11 esatti su tutti 144 coefficienti, generati via coalescenza centrale forzata; 3.060 chart. 75 possono dare circuiti a quattro colonne, uno a cinque, nove solo i vecchi supporti; quindi la ricerca non è chiusa. Gli output corretti dei semi 8/9 sono nel suffisso repaired. Nessuna pretesa di inequivalenza per isotropia.
- C79: pilot esatto sulle componenti ricche di nove semi; 2.779 strati/terne e 28 residui iniziali, tutti su linee con quattro supporti. Recount a dimensione supporto10 in C79-HK-coalesced-refined.json, con più stratificazioni (non comparare direttamente conteggi).
- C80 in corso: taglio più forte basato su span congiunto delle colonne/righe di TUTTI i covettori che annullano il complemento di S, non solo il rango massimo di uno. Sorgente fmm_involution_hk_all_contraction_dimensions.py, output C-FMM-80-HK-coalesced-all-contraction-dimensions.json. Leggere a lavoro concluso; sopravvivenza significa soltanto rilassamento compatibile. Idea successiva: per ciascuna terna comune attiva, p/q sono basi; applicare tagli esatti di direzione anche ai fattori dispari e il blocco 101 nelle altre 4 coordinate Y pari, o pilotare la soluzione completa sui residui. Se il nuovo prodotto è fissato, i due blocchi misti non dipendono da alcun parametro.
- C77 in corso: multi-homotopy numerica per 9+4. Miglior homotopy al momento 0,035637; raffinamento 0,005537 con prodotto di norme orbitale da circa 1.673 a 39.999. Non è rank22, non dichiarare border verificato. Il seed proviene da Laderman, coppia 20/21 sostituita da un fisso grado 110. Risultati C-FMM-77-involution-9pair-laderman-homotopy.json e C-FMM-77-involution-9pair-deep-refine.json. F3 10+2 non risolto, calibration Laderman23 ok.

## Aggiornamento dopo C80

- C85 elimina tutti i residui ricchi dei nove semi pilota tramite biortogonalità (il proiettore QᵀP diag del rango dispari esatto) e due contrazioni incrociate. C86 generalizza: D QᵀP è un proiettore idempotente di rango3 per m coppie attive; difetto di rango m−3. C88/C98 test aggiuntivi su alcuni semi, non chiusura degli 85.
- C95: minimo 24 esatto se un solo vertice è attivo in un'involuzione interna. C99: se tutti e tre attivi, firma 22 con al più 3 coppie impossibile; esiste testimone noto 23 Ballard–Ikenmeyer–Landsberg–Ryder, ricontato C97, 10 coppie+3 fissi. C97 best numerico22 0,00327, non formula. C77/C87 H involuzione due vertici, 9+4 raffinato ≈0,003923, ma product norme ≈70.399, non border certificato.
- C91: rank22 razionale con esattamente due termini polari 2-adici indurrebbe una formula minima F2 con terna tangente; prova su ogni ordine. Nessun match in 44.126 verificati di Perminov (C90), 62.230 verificati di Kauers (C92) e 699.998 flip (C93), nessuna prova globale. C94: 1.377 formule razionali23 con 2 poli, 1.108 residui24 con terna tangente; C96: 961.728 flip preservanti terna, nessun 24→23. La soglia F2=23 primaria arXiv:2612.19539, non si trasferisce in generale a Q.
- C100: rango wedge Cartan esatto4 e tutti i quattro wedge traceless, da centralizzatori e proiezione della Segre. C102: **classificazione completa in un solo template tetraedrale** tramite indipendenza delle quattro rette kernel. Vale anche over F2 (con i lemmi geometrici over chiusura algebrica e normalizzazione su F2; la Frobenius elimina la radice cubica). Se una formula ciclica C3 rank22 ha 4 orbite noncubiche e 10 cubi, si fissano gli spazi delle quattro orbite, restano cambi SL3 locali e cubi. C101/C103 pilot reali con slice centrale esatta e wedge fisso (C103), non rank22.
- **C114 verificato e comunicato:** nella classe ciclica rank22 razionale con 4 orbite noncubiche + 10 cubi, tutti i casi con ≤4 tensori semplici polari a 2 sono impossibili, ogni ordine. C104 due; C110 (C108/C109) tre e quattro in due coppie, C111 quattro un'orbita+un cubo; C114 quattro cubi con stesso residuo. Metodo C114: algebra locale binaria lunghezza≤4, target diagonale fissato dal template (614.656 mappe), 86.016 flattening esatti residui, zero possibili. Nessuna conclusione ≥5 o rango22 generale. Il caso tre poli normal form è C107, poi eliminato. La distinzione polo tensoriale vs coefficiente scalato è necessaria.
- Proseguire in una nuova classe numerica C3: 9 cubi trace-active + uno traceless, frame ortogonale in dimensione9; e alternativa 10 trace-active con inerzia 7+/3− oltre alla già provata 6+/4−. Proseguire anche sulla classificazione polare ≥5 (se cinque cubi, l'algebra modulo2 ora può avere lunghezza5/multicluster; attenzione al caso E di dimensione2, grado≤3 non necessariamente genera l'intera algebra; se una orbita+2 cubi, servono residue multicluster e identità centrali).
- **C123 verificato/comunicato:** in ogni rank22 razionale ciclica esterna con 4 orbite noncubiche + 10 cubi servono almeno 6 termini tensoriali 2-adicamente polari (ordini arbitrari), unendo C104/C110/C111/C114/C120/C121/C122. Non estendere alle altre firme o al rank su Q.
- **C124+C125/C126:** fissando razionalmente il template tetraedrale C102, sono esclusi anche esattamente 6 poli tutti d'ordine1; due sole orbite polari escluse ad ordini arbitrari in questa base. Mixed one orbit+3 cubes: 4.608 test radicali; sei cubi: 516.096 flattening, tutti fuori. Prossimo: ordini più profondi (algebre locali a sei punti), oppure facilitare la costruzione con nuova parametrizzazione rank22.
- **C127–C130 verificato/comunicato:** nel template normalizzato, sei soli cubi polari impossibili a ogni ordine, con prova dell'integrabilità anche in dimensione E=2/3 (C130), più tre coppie in C126 e un riconto Gorenstein/atomi/isometria per al più due cluster (43 algebre, 7.304 forme, 8 orientazioni e 120 forme normalizzate target, zero). Quindi in base normalizzata esattamente sei poli implica una sola orbita e tre cubi, almeno un ordine ≥2. Non implica rango ≥23. Prossimo: configurazione mista e/o una nuova costruzione.
- C131 esclude anche la terza variante Wedge primitiva su tre direzioni distinte di un piano per esattamente sei poli (1 orbita+3 cubi); C134 riduce W nonprofonda a H tridimensionale con due correzioni, C135 ha sopravvivenze nel rilassamento, non è un'esclusione.
- C132–C145: fattorizzazione Hessiana esatta localmente; il rilassamento numerico ha rivelato la famiglia cubica 10D a quattro difetti puri con abcd=1 (necessità: Pfaffiano misto C141; sufficienza generica: estensione Frobenius simbolica C144). Jacobiana 37 su 40 in un punto: componente 3D localmente isolata del rilassamento. Il complemento anche nonciclico ha border rank≥13 su punti verificati e genericamente (Koszul C145), perciò non dà rank22.
- C147: nuova classe p=5 orbite +7 cubi, caratterizzata completamente rispetto ai wedge nontraceless. O un wedge zero e quattro traceless C102, o folla di cinque veri wedge con esattamente due nontraceless che condividono un piano e raggruppati formano uno slot C102. Passare alla costruzione dello slot scisso.
- **C150/C151 identità esatta forte:** in tutto lo spazio affine tetraedrale 40D nessun residuo associativo. Un funzionale intero a 9 entrate sui commutatori è identicamente 1 per tutti gli 861 monomi. Esclude 4+≤9 cubi e **tutto** il ramo 5+7 di C147 con uno slot a wedge nullo (centro impone somma ortogonale di un'algebra binaria associativa e sette cubi diagonali). Resta solo il vero slot scisso per p=5.
- C155/C158 audit indipendente: minore di Koszul 241×241 = costante intera nonzero per a^(−2)b²c^(−2), in tutto abcd=1. Uniforme in caratteristica zero: il complemento nonciclico della famiglia C144 ha border rank≥13 a **tutti** i punti.
- C153: nel p5 con slot scisso, rango centrale due è impossibile. Le sette cubiche diagonalizzerebbero il complemento della correzione proiettiva; le relative slice commuterebbero su ann(U+t), quindi anche su ann(U) aggiungendo l'unità I, contro la stessa identità C151, che usa E11,E12,E13∈ann(U₀). Restano rango centrale 3/4.
- **C172 chiuso e comunicato:** nessun rank≤22 ciclico esterno con precisamente cinque orbite noncubiche over chiusura algebrica in caratteristica zero. C151 chiude wedge nullo. Per slot scisso C160–162 danno tre piani finiti equivalenti e affine 7-cubi; C163/C165/C166/C167 forzano centro 5/6 e due shear a zero; C169–C171 eliminano entrambi gli shear rimanenti nonzero, gli assi, e l'origine con la singola entrata fissa 1/3. Restano p4+10, p6+≤4, p7+≤1 e il rank22 generico. Nessuna pubblicazione.
- C173/C176: normalizzazione per 6 wedge tutti nonzero e a traccia attiva via E abeliana 2D (quattro classi) e un grafo simmetrico A dei bivettori. Costruito seed Cartan esplicito razionale con E diagonale, 729 controlli. C174 nessuna formula anche nel rilassamento su quel seed. C175 prova costruttiva distinta: 6 orbite ottenute da due scissioni attive del template tetraedrale, 4 cubi.
- C177/C178: nessun quartetto di atomi cubici ortogonali nell'annullatore di un singolo slot, in tutto il rilassamento tetraedrale (tre punti isolati più una 2-famiglia, incompatibili quattro a quattro). Esclude p6+4 con tre wedge true attivi con piano traceless comune, e il sottocaso un wedge nullo + due scissi attivi di supporto congiunto≤5.
- C179: p6 con esattamente tre wedge attivi; la loro somma non può essere decomponibile (altrimenti C178), dunque vero rank2 wedge con retta comune singolare a e supporto attivo 6D. Mod quella retta gli altri tre wedge hanno il solo tipo conica a due colonne se rang(a)=2, oppure il tipo di due piani di contrazioni minime se rang(a)=1. Non è ancora l'esclusione del ramo.
- C181/C182: ricalibrate esattamente sulle 729 coordinate le formule pubblicate standard-cicliche 6+5 di Laderman (da Ballard §2.3) e 7+2 di Ballard §2.4. C183 omotopie fixed-wedge sparse.
- **C185:** p6+≤4 escluso quando tutti e sei i wedge sono veri e ogni orbita ha esattamente un fattore trace-active (sottosettore di C181). Le due restrizioni alla sottoalgebra F=I+ann(D) costringono F split diagonale. Le sei slice fuori diagonali hanno ranghi minimi coordinati; senza update manca il verso proprio dei 3-cicli (e le diagonali di cubo annullano l'eventuale cube f³). Con un update rank1, la commutazione impone un supporto a stella o in un 2-ciclo, che non dà i coefficienti del verso proprio; la singolarità di tutto il pencil contraddice i ranghi congiunti pieni. Non copre orbite con due o tre fattori attivi.
- C186: p7+≤1 escluso con ≥2 wedge nulli (due nulli: saturazione 4+2+2+1 forza blocchi ortogonali, tutti tranne lo slot scisso associativi → C153). Per p6 tutti attivi con al più uno slot a due/tre fattori trace-active, F non può essere un'algebra locale 3D; eventuale F con numeri duali misti richiede una sola uscita indipendente fuori F nel prodotto ristretto.
- C187: p7 tutti wedge veri e attivi, se al più uno slot è multi-traccia, F=I+ann(D) dev'essere split semisemplice 2D; serve un cubo fisso su uno dei due proiettori e l'unico slot eccezionale deve avere **tre**, non due, fattori attivi. Segue dal rank2 della moltiplicazione su F; non elimina quel sottocaso a tre tracce.
- C188/C190/C192: nel taglio di Ballard §5.3, T₂ ha border rank12 esatto (Koszul proiettato230), T₁ rank **ciclico** esatto11 (wedge supporto8 individua canonica scissione 5+3, misto A⊗W⊗W ha rango2 da due cubi). Rango ordinario T₁ 10 o 11, non chiuso; C191 cerca 10 nonciclico. Niente rank22 accorciando soltanto i blocchi e mantenendo T₁ ciclico.
- C189: le quattro cubiche locali tetraedrali di sola forma Hesse (quattro monomi) non permettono un ranks22: tutti 240 tipi complessi nonnormali esclusi dai monomi Laurent di Pfaffiani C180; tutte le 16 orientazioni normali provate esattamente. Questo non forza una cubica generica a diventare Hesse.
- **C194–C195:** T₁ di Ballard ha rango ordinario **11** esatto (T₂ border rank12). Sostituzione uniforme: nel chart quotiente per una qualunque prima forma con coordinata 2 nonzero, la Koszul ha minore 181×181 costante **1** (audit indipendente). Un ipotetico rank10 deve avere una prima forma nel chart e dopo proiezione lascia ≤9 termini, Koszul≤180. Non è un lower bound di border rank di T₁, né un limite globale per MM3.
- **C196–C202:** nel taglio di Ballard, lo spostamento di una singola colonna ha 9 tipi modulo rotazione. Sette non portano a rank22: quattro per Koszul costante (C196, verso T₂), tre per sostituzione uniforme indipendentemente auditata (C202: T₁ + ID 12/13/14, rango esatto12, minori 181 det1 / 201 det−1 / 181 det−1). Rimangono T₁+11 e T₂+0. C197 degree4 XL tetraedrale non produce unità modulare (non è una prova di fattibilità).
- **C203–C205:** esatto r(T₁+colonna 11)=12, ottavo dei 9 trasferimenti tra i blocchi di Ballard. Dopo 199 pivot di Koszul, sette minori residui sono i sette quadrati delle coordinate traslate e forzano un'unica retta di fattore in una carta; dopo quel quoziente la seconda sostituzione ha un minore costante 55 det1 contro il limite 54. Audit esatto indipendente C205. Resta T₂+cubo 0.
- **C215:** esclude l'ultimo tipo dei 9 trasferimenti Ballard di un solo prodotto e successiva ricompressione del ricevente: r(T₂+cubo0)=13 esatto. Dieci minori 2×2 forzano 5 righe del piano di sostituzione; sui due parametri liberi della riga 4 c'è un minore uniforme 101 det1, soglia 100. Anche il cedente resta minimo: il suo rango scende di esattamente uno per subadditività da C195/C188. Non esclude altri tagli o rank22 generale. Avviati C210 (trasferimenti di due prodotti) e scambi uno per lato.
- **C217:** nel sottoramo C187 di 7 orbite true/all-active +1 cubo e una sola orbita multi-traccia, l'eccezione non può agire sul proiettore di rango1 neanche sui complessi. La retta di kernel diventa isotropa, e la condizione cubica uvw=0 insieme alla quadratica u²+v²+w²=0 e u+v+w=0 ne forza l'annullamento. Sul proiettore rango2 le due rette sono distinte, nonisotrope e ciascuna annulla esattamente una deviazione; ramo ancora aperto.
- **C218:** in C217 con eccezione sul proiettore rango2, esattamente due orbite ordinarie agiscono sulla slice Q di rango1, con gambe pure Y/X, e almeno una non agisce pure su P (rango 7−2>4 altrimenti). Con entrambe non attive su P, il piano di deviazioni U è contenuto in almeno uno dei supporti di β_P; U⊂sl₂* escluso grazie a indipendenza di quattro forme sul blocco 2×2 e incompatibilità delle rette di kernel sinistra/destra.
- **C219:** nel ramo reale C217/C218 si esclude esattamente una μ_i nonzero. Il kernel sinistro delle quattro orbite P-only si divide in Y₁ e un piano; polarizzare la cubica lungo Y₁ forza triangolare il blocco 2×2 di r, che è incompatibile con tr(r²)<0. Resta μ₁=μ₂=0 e U confinato in uno dei due supporti; il caso complesso con una μ nonzero resta aperto.
- **C220:** nel caso μ₁=μ₂=0 one-sided, si riduce la geometria a due soli valori 0 e 1/(3γ) per la norma-traccia di u_R (fattorizzazione della cubica sul kernel di destra delle quattro orbite P-only). Sui reali si esclude anche che la direzione X₁ si allinei a uno dei due assi Q, via triangolarità forzata; restano i due tipi misti.
- **C221:** eredità della minimalità dai blocchi Ballard aumentati C215. Tutti i 44 scambi 1-per-lato sono esclusi, e tutti i 75.619 sottoinsiemi nonvuoti con ≤1 termine da uno dei due blocchi sono minimi. Una ricompressione locale che scende a rank22 richiede almeno 2+2 prodotti, quindi almeno 4. In scansione esatta il caso 2+2.
- **C222–C229:** tutti i 145.498 sottoinsiemi di 1–6 prodotti Ballard hanno rango ordinario uguale alla cardinalità. I tre residui da 6 dopo il primo scan sono chiusi da due proiezioni 3D Koszul di rango 11 e da una matita concisa 5×5×4 identicamente singolare (rank5 richiederebbe una slice invertibile). Per un rank22 tramite ricompressione di una singola sottosomma servono almeno 7 prodotti. Settuple ancora in scansione.
- **C233:** tutti i 390.655 sottoinsiemi nonvuoti di ≤7 prodotti Ballard sono minimi in caratteristica zero. Su 9.139 settuple oltre flattening, 9.122 escluse via Koszul e 17 via identità esatte L² = combinazione di minori 2×2 (max sette addendi) che costringono il luogo rank1 delle slice in un iperpiano. Per rank22 tramite una sottosomma servono almeno 8 prodotti; C231 ottuple è in corso.
- **C236:** esclude anche g=0 nel sottocaso reale residuo C220. La parte R di s è proporzionale a r e quindi s spegne entrambe le gambe delle quattro orbite P-only. Valutazione mista (Y,X₁,s) e polarizzazione della cubica in s+λX₁ danno un'autoretta reale del blocco traceless R(s), in conflitto con tr(R(s)²)<0. Resta solo g=1/(3γ) nel ramo reale one-sided.
- **C254:** tutti gli 880.969 sottoinsiemi nonvuoti di ≤8 prodotti Ballard sono minimi in caratteristica zero. 180 ottuple dopo Koszul: 152 con quadrati di forme lineari nel luogo rank1 (audit C251), 27 sostituzioni uniformi (C242), una sostituzione forzata con seconda soglia 11>10 (C245). Dunque una singola sottosomma ricompressa a rank22 richiede ≥9 prodotti. Scansione distinta C246 sui gruppi di nove.
- **C257:** i trasferimenti singoli restano impossibili dopo GL₂ arbitrari nelle tre coppie iniziali Ballard. Due gambe esterne forzano additività di 1; i tre casi rimanenti sono equivalenti a tre rappresentanti con Koszul 242/73/73, audit indipendente C256. Soprattutto, c=C₁+C₂ apre tre contatti misti esatti con T₂ (C250), quindi ora si cercano più flip accoppiati. Pilot C253: 343 semi, 5.184 varianti, nessuna fusione diretta.
- **C263:** certificazione simbolica dei contatti dell'intera famiglia ciclica mista C257. Cinque ideali per modo, massimo 9 contatti in soli due punti esatti. Tutti i 105 sistemi per fondere 23→22 con un unico GL₂ addizionale sono incompatibili (nemmeno doppia appartenenza ai piani). Restano più flip o ricompressioni più grandi su questi nuovi semi. C262 processa le appartenenze di un solo piano per il secondo flip.
- **C266:** dopo qualunque seme della carta GL₂ mista ciclica C263, nemmeno due flip ulteriori arbitrari creano due gambe parallele. C264: 34 coppie disgiunte compatibili, 102 condizioni d'intersezione impossibili. C262/C265: 10 rotte di contatto nuovo per sovrapposte, 600 condizioni necessarie vuote; una fusione interna alle tre colonne è vietata da flattening rank3. Restano ≥3 flip, famiglia iniziale nonciclica o ricompressioni più larghe.
- **C274:** versione asimmetrica a 9 parametri dei GL₂ misti: anche qui impossibile fondere dopo ≤2 flip ulteriori, verificato con ideali esatti in C268/C269/C271. Il massimo di 9 contatti si ottiene in 8 punti parametrici che in realtà sono un solo seme a meno dello scambio dei due termini in ciascuna regione. C273 cerca percorsi razionali più lunghi.
- **C287:** anche il seme Ballard modificato con 9 contatti è minimo su tutti i 390.655 sottoinsiemi nonvuoti di ≤7 prodotti. C259 oltre flattening/Koszul lascia 10 sestine (chiuse da luoghi rank1) e 138 settuple (136 identità quadrate, 2 quozienti con minori det±1). Per il seme modificato le ottuple hanno ancora 1.121 candidati dopo Koszul. C276/C286 aprono la via degli scambi rank-preserving di triadi 2×2×3.
- **C295:** escluso *interamente sui reali* il ramo 7+1 in cui tutti i sette wedge sono veri e attivi e al più un'orbita ha più di un fattore a traccia nonzero (C187). Ultimo caso g=1/(3γ): matita delle quattro orbite P-only deve commutare; perfino permettendo tutte le coppie Q, identità simbolica 1 = 32 entrate di commutatori, minore pivot 387420489·e⁷/8, eccezioni e=0,−2/3 e ℓ=(0,1) chiuse da identità esatte indipendenti C293/C294. Non è 7+1 generale, né rank22 globale.
- **C298:** normalizzazione complessa dopo C295. Per μ entrambe nulle, g=1/(3γ) già escluso C293/C294; g=0 ha u_R∈{0,E12,E21} e un parametro ℓ. Per una μ nonzero, saturazione di rango e cubica dei kernel danno otto famiglie a un solo parametro μ (due direzioni relative e due segni ℂ), con de speciale solo a μ=2 o 1/2. C296/C297 cercano certificati simbolici, ancora non una chiusura complessa.
- **C318:** il ramo C187 con due orbite Q pure su Q (μ₁=μ₂=0) è chiuso anche su ℂ. Per g=0: u_R=0 dà 0=1 da 3 righe, e u_R=E12/E21 danno 1 da 2 commutatori nella carta simbolica (C302/C313); sei punti speciali verificati separatamente C304. Per g=1/(3γ) copre già C293/C294. Resta esattamente una μ nonzero sul complesso, carte C312 con sole eccezioni finite in corso.
- **C319:** per tutti i wedge nonzero, contando m orbite attive, e multi-traccia e c cubi, la slice del prodotto con I sull'annullatore comune impone m+e+c≥9. Per 7+1 e ≤1 multi-traccia ciò forza automaticamente tutti attivi: estende C295 senza quell'ipotesi preliminare. Per 6+4, e=0 forza m≥5, con nuovo bordo m=5,c=4, dimF=4.
- **C320:** p7+≤1 con un wedge nullo e nessuna orbita vera multi-traccia escluso su ℂ. L'orbita nulla è ≤3 cubi nello stesso spazio binario, dunque le uscite cubiche sulla slice I hanno span≤3; C319 forza sei orbite vere attive e C185 chiude. Con C186 e il caso tutto vero C319, si esclude ogni p7+≤1 privo di multi-tracce fra gli slot veri.
- **C325:** estensione integrale a ℂ del teorema C295: nessuna formula 7+≤1 con tutti i wedge veri e al più una orbita a ≥2 gambe attive (l'attività delle sette è dedotta da C319). Quattro carte generiche del caso μ nonzero certificate e auditate in C316; sedici prove di punto C321 tutte rigiocate, copertura esatta congelata in C325. Con C318 e C217 si esaurisce tutta la classe, non 7+1 generale. Resto su più eccezioni/altre firme.
- **C326:** avviato e=2 dopo C325. Con tutte attive, F=3D impone esattamente due eccezioni triple sui proiettori diagonali rank1 e un cubo sul terzo; sul reale le cinque coppie ordinarie hanno basi 5D, due pure gambe sul proiettore Q. Pilot costruttivo C322. Con F=2D e tre direzioni centrali, le uscite sono i polinomi di Lagrange S_j(A) e impongono tr Π_j(A−α_j I)=0; al più una eccezione binaria se A è regolare split.
- **C328:** con due eccezioni e F split 3D, nei kernel sinistro/destro delle cinque orbite ordinarie, le due triple di deviazioni hanno stessa somma di quadrati e prodotti opposti, dunque sono opposte a permutazione (anche ℂ). Sui reali ciascun kernel è una retta. Vincolo esatto discreto per la prosecuzione, non esclusione del ramo.
- **C329:** nel sottoramo reale C328, normalizza i blocchi interni dei kernel r_R=(1,−1), s_R=(1,−k). Cauchy dà k∈[1/4,4]; se le due permutazioni delle deviazioni hanno stessa parità, allora k=1 (uguaglianza più vincolo di fase salvo rotazioni coincidenti). Ramo ancora aperto.
- **C331:** escluso su ℂ p6+≤3 con tutti i wedge veri e attivi e una sola eccezione a esattamente 2 tracce. Dopo C186 si è in F split, tre cubi coordinati, H=v⊗w+w⊗u+w⊗w; kernel comuni unidimensionali da identità di grado 2+3. I due blocchi ordinari rank2 di P₂/P₃ lasciano ≤1 rank fuori P₁, e l'unico slot rimanente non può dare i coefficienti del 3-ciclo orientato corretto. Si applica anche a 7+1 con 1 wedge nullo, 6 attivi, eccezione binaria e F split (lo slot nullo si scinde in 2 cubi).
- **C332:** escluso su ℝ p7 tutti wedge veri/attivi con due eccezioni, F split 3D. Su ℂ le cinque coppie ordinarie sono indipendenti (nuova prova) e almeno uno dei kernel deve avere traccia quadratica zero. Nei casi nonisotropi le slice rank2 obbligano un unico slot condiviso fra le due eccezioni, che azzera un 3-ciclo orientato.
- **C333:** chiuso anche su ℂ tutto il ramo C326 con F3, due eccezioni, sette wedge veri e attivi. Nel residuo C332 i due kernel devono essere isotropi; l’unica coppia ordinaria condivisa porta a un 3-ciclo impossibile (S₁/S₂) oppure a due slice indipendenti che dovrebbero stare sulla stessa retta (Q/S_i).
- **C335:** su ℂ escluso p7 senza cubi con 7 wedge veri/attivi e due eccezioni. In F2 split, H_Q ha un asse X e uno Y mentre H_P è confinato a sl₂; le cinque coppie sono indipendenti, e su sl₂ tutte le alternanze spariscono benché la traccia del commutatore valga 2.
- **C338:** p7+≤1, un wedge nullo, sei veri tutti attivi e una sola eccezione vera a due tracce, escluso su ℂ senza ipotesi su F. C331 copre F split; per il tipo duali×campo la cubica binaria più il cubo devono annullare il radicale nella restrizione a F, costringendo l’unica eccezione a produrre insieme nI=n e n²=0.
- **C339:** p6+≤3, sei veri/attivi e una sola eccezione tripla: esclusi i tipi nonsemisemplici e il caso F diagonale con quattro nodi centrali distinti/nonzero (più generalmente ogni caso con cubi e media diagonali). Resta un cubo centrale nullo o un nodo ripetuto con uscite fuori F.
- **C342:** in C339 chiuso il caso di un cubo con restrizione centrale nulla. Le due slice interne esigono due direzioni indipendenti fuori dalla diagonale esterna, mentre il cubo traceless può offrirne solo una. Per p6+≤3 con una tripla eccezione resta soltanto un nodo centrale ripetuto e uscite non puramente diagonali.
- **C343:** in p6+≤3 con una tripla eccezione, escluso nodo ripetuto fra due cubi, e anche ripetizione eccezione+cubo salvo H rank3 con Q₂,Q₃ entrambe rank1. Nel residuo un arco 23/32 è assente da entrambi i supporti; rimane da controllare una singola entrata del quinto prodotto.
- **C344:** chiusura su ℂ di p6+≤3 con sei wedge veri/attivi e una tripla eccezione. Nell’ultimo residuo C343, fissare E23 costringe il quinto prodotto ad agire solo nel blocco entrante×uscente; allora i due supporti comuni di H dovrebbero contenere quattro coordinate in dim3. Insieme a C331, nessuna eccezione singola (né binaria né tripla) è possibile in questa classe.
- **C345:** chiuso su ℂ p7+≤1 con un wedge nullo, sei veri/attivi e una sola eccezione tripla, incluso il nullo binario di rango3. Con C338/C320 è chiuso tutto il bordo a un nullo e al più una vera multi-traccia (sei veri attivi).
- **C347:** sottoclasse di rank22 p6+4 su ℂ esclusa: una tripla eccezione, tutti gli output centrali puri, fino a due cubi traceless. Due slice imporrebbero una matrice di valutazioni invertibile dei due cubi, ma il blocco X×X nullo forza entrambi a sparire. Copre i nodi tutti distinti senza quattro collineari.
- **C351:** p6+4 con una eccezione binaria, F split, tre cubi centrali e uno traceless, escluso su ℂ. L’identità cubica sul kernel rende z proporzionale a w e conserva le cinque coppie indipendenti; le due slice incrociate non possono essere coperte dal solo cubo traceless.
- **C352:** in p6+4 con F split ed eccezione tripla, esclusi tutti i cinque nodi centrali distinti anche con quattro collineari. Con deviazioni collineari, una slice quasi interna separa 2+3 coppie ordinarie: quattro vere matrici incrociate non possono stare nello span di tre. Residuo: nodi ripetuti nonpuri, tipi non split e altre firme.
- **C355:** condotte verifiche indipendenti C350 (operazioni esatte, equazioni, sostituzione forzata) su 69 ulteriori novuple Ballard rispetto a C340. Restano 16 dei 1.398 candidati dopo Koszul; 1.382 certificati in quell’insieme, nessun rank22 emerso. C353/C354 sono ancora in corso.
- **C357:** p6+4 con F split e una eccezione binaria, esclusi i quattro cubi centrali distinti (λ può coincidere o no con uno di essi). Quattro collineari si riducono a tre coppie esterne che dovrebbero generare quattro slice; i blocchi misti annullano l’unico contributo binario extra.
- **C358:** nel tipo duali×campo per p6+4, i cinque prodotti centrali si separano necessariamente in 4 sui duali + 1 sul campo. Se l’eccezione è binaria, la sua uscita è il radicale e due cubi duali sullo stesso nodo hanno pesi opposti e differiscono lungo il nilpotente. Normale esatta, non ancora esclusione.
- **C359:** esclusa F duali×campo con una eccezione binaria in p6+4. Su F×D×D restano cinque coppie ordinarie indipendenti; la slice nilpotente imporrebbe di togliere una posizione sottodiagonale da β_P abbassandone il rango, ma il rango resta 3.
- **C361:** in p6+4 con eccezione tripla, F duali×campo, esclusa eccezione isolata su Q e anche eccezione duale con λ(n)≠0. Il tipo nonsemisemplice si riduce a λ(n)=0 nel gruppo duale; nessuna chiusura del residuo.
- **C362:** l’amalgama di molte carte proiettate forza il quoziente intero e chiude 7 ulteriori novuple Ballard (C356, audit indipendente C360). Restano solo 9 dei 1.398 candidati dopo Koszul; 1.389 certificati in quell’insieme. Nessun rank22 emerso.
- **C363:** la rotazione ciclica nativa non chiude altri casi: C246/C255 sono già indicizzati per orbite cicliche. I nove residui C362 sono otto orbite di tre e una fissa, quindi 25 sottosomme concrete di 817.190, non nove sottosomme concrete.
- **C371:** audit indipendente D93/D103/D105/D106 (M4×2×5): nessuna lacuna sostanziale trovata; conto Hilbert 1,10,19,20,… verificato. Il risultato è già riportato in Lean; metodo alternativo, ripresa MM3.
- **C375:** nel caso p6+4, binaria e ripetizione del proprio nodo, si conservano cinque coppie ordinarie indipendenti. Esclusi H rank3 nei casi j=0 e j=2 tramite pairing inverso sul piano comune, e m proporzionale a w. Restano j=1/degenerazioni.
- **C376:** chiuse altre 6 orbite di novuple Ballard (audit indipendente C374). Una decomposizione di rank8 con un modo conciso 7D richiederebbe 7 slice indipendenti di rank≤2 con un unico prodotto residuale comune; i luoghi esatti e i supporti lasciano span≤6. Restano 3 orbite (9 sottosomme concrete su 817.190), tutte con modo massimo 6. Nessun rank22 emerso.
- **C383:** chiuso anche j=1 nel ramo C375 rank H=3: se il supporto destro esce, l’inverso sul piano comune forza il radicale a essere la coordinata 12 o le due slice esterne rimangono sulla stessa riga. Restano ranghi degeneri e ripetizione su altro nodo.
- **C384:** chiusi anche i ranghi degeneri del nodo ripetuto dalla stessa binaria. Per p6+4, una eccezione binaria e sei veri attivi resta solo F split con un nodo cubico ripetuto diverso dal nodo dell’eccezione.
- **C385:** nel residuo binario p6+4 con nodo ripetuto differente, si provano ancora cinque coppie ordinarie indipendenti. Con z fuori da entrambi i supporti del nodo ripetuto, eventuale condivisione con β₃ forza z nel piano 23/32. Restano da chiudere le normali.
- **C392:** novuple 449 provata minime via immagine della Koszul dei commutatori: rank11 forzerebbe a_s in uno spazio dim3, ma il sistema wedge ha ranghi 9/10. 33 ancore esatte garantiscono una scelta forte per ogni rank8; audit indipendente C390. Restano 273/352: 6 sottosomme su 817.190.
- **C395:** ultimo ramo binario, z fuori O₂/I₂: la prima slice ordinaria ha rank≤2 e quindi usa al più due delle cinque coppie. Con pivot β₁(r,s) nonzero è differenza di due rank1, una deﬁnita dalle due proiezioni di z.
- **C396:** chiuso il sottocaso rank H₁=1 nella ripetizione binaria su nodo diverso. Sopravvive solo H₁ rank2 e S₁ rank≤2, con le strutture residue C385/C395.
- **C398:** se S₂ condivide con β₃ nel residuo binario, esclusi tutti i riusi P₁ salvo l’unica coppia mista. Questa richiede 2καβ=1, blocco esterno simmetrico e pairing inverso γ l_b r_a=1. Altri regimi S₂ non chiusi.
- **C406:** chiuso l’ultimo tipo misto C398, quindi nessuna condivisione fra S₂ e β₃ nel ramo binario residuo. Modulo w,z, una vera slice ha una sola entrata diagonale, mentre le tre ordinarie possono estrarre le due diagonali in un solo rapporto fisso.
- **C407:** nel regime binario residuo 3+2 disgiunto il pivot β₁(r,s)=0 è impossibile. Le due coppie della slice 1 obbligano w su 13/31 e z nella stella 1; la slice E23 proiettata produce una colonna diversa da quella disponibile.
- **C412:** chiuso anche il regime 3+2 disgiunto con pivot nonzero nel residuo binario. Sopravvive soltanto z∈O₂ oppure I₂ e H₁ rank2; le forme sono ormai in normalizzazione finita.
- **C413:** COMPLETO: tutte le 817.190 novuple Ballard sono di rango ordinario 9 in caratteristica zero. Le ultime due (273/352) chiuse senza ancore tramite immagini della Koszul completa; audit indipendenti C408/C409. Una ricompressione locale dei prodotti originali verso rank22 richiede almeno 10 termini; non è il limite globale di MM3.
- **C417:** CHIUSO su ℂ tutto p6+≤4 con sei wedge veri e attivi e una sola eccezione esattamente binaria. L’ultimo caso z∈O₂/I₂ si esaurisce dal grafo della slice 2 e da un 3-ciclo orientato. Non copre una tripla eccezione, più eccezioni, o rank22 nonciclico.
- **C418:** anche con una tripla eccezione p6+4, cinque contributi centrali su quattro nodi distinti sono esclusi in F split; un singolo nodo ripetuto ricade nelle strutture dei supporti C343/C352. Restano ripetizioni multiple e F duali λ(n)=0.
- **C419:** p6+4 F split con una tripla eccezione singleton e due nodi cubici doppi, escluso. I due aggiornamenti rank1 orientano i kernel in modo opposto, separando le coppie e forzando tutte nulle sul ciclo corretto.
- **C420:** tripla eccezione isolata e tre cubi ripetuti su altro nodo, F split: esclusione con piano di deviazioni 2D e nessuna coppia di pesi opposti. Si riusa C332/C333 una volta dedotte tutte le valutazioni nonzero sui kernel.
- **C421:** esclusa la deviazione collineare nel cluster di tre cubi lontano dalla tripla eccezione. Resta dim2 con coppia di pesi opposti e almeno un kernel che annulla la tripla.
- **C423:** nel cluster tripla+due cubi si provano le cinque coppie indipendenti per isotropia separata. Esclusi W=2, H=3 e H=4 con j≤2; restano W=3 con H≤2 o H=4,j=3.
- **C426:** chiuso l’intero cluster tripla+due cubi sullo stesso nodo (altri due singoli); il caso estremo H rank4,j=3 dà un piano a quadratica/cubica nulla ma con due forme indipendenti, incompatibile con la tripletta isotropa.
- **C427:** nel gruppo tripla+cubo / due cubi / cubo le cinque coppie risultano indipendenti anche con un kernel asimmetrico: la restrizione quadratica simmetrica di rank1 sul kernel destro forza m a sparire sulla direzione E31, contraddizione.
- **C428:** anche con un cubo completamente traceless si chiude la ripetizione del nodo della tripla. Le slice con lo stesso arco due volte annullano il tentativo del cubo extra di coprire l’incrocio mancante.
- **C429:** chiuso il residuo con un cubo completamente traceless e nodo ripetuto diverso dalla tripla. Con C347/C428 nessun cubo traceless è possibile in F split, una tripla eccezione p6+≤4 con tutti e sei attivi.
- **C430:** chiuso tutto il cluster di tre cubi lontano dalla tripla. Nell’unico residuo, la simmetria della slice I trasporta il vettore da K a L; la slice asimmetrica del nodo 2 non può annullarsi sui due lati.

- **C431:** C427 con z in O₂ o I₂: escluso rango H₁≤2 e, a rango3, tutti i riusi salvo una coppia da ciascuna S₂/β₃. Nella frontiera, si esplicita il quoziente che costringe un arco a sparire almeno da W.

- **C432:** chiuso il caso orientato residuo C431: sulla stella 1 la vera slice di un arco mancante obbliga R ad avere riga entrante; il blocco β₁ costringerebbe il supporto comune W a dim≥4. Se l’arco manca solo da W, la colonna di A fuori stella indica direttamente la riga di R.

- **C433:** chiuso anche z non orientato con rank H₁≤2. Il pivot dai kernel forza W nel supporto della stella 1 e riduce alla stessa forma rank2 di C429 o a una sola coppia standard. Restano solo due rami con rank H₁=3.

- **C434:** nei blocchi non orientati disgiunti, pivot nonzero e rank S₁=3 esclusi in tutti i profili. La parte residua 2×2 di H₁ è invertibile, rendendo visibile dove le proiezioni dei supporti si scindono; poi manca un arco di una slice incrociata.

- **C435:** escluso anche il pivot zero nel ramo disgiunto: il coefficiente che rende H₁ rank3 rende S₁ rank3 a pivot zero, e i tre profili scindibili sono incompatibili col pivot o perdono una slice. Resta pivot nonzero con S₁ rank2 e la condivisione.

- **C436:** chiuso tutto il ramo non orientato disgiunto. Nel residuo rank S₁=2 obbliga la terza forma w a coincidere con una delle proiezioni di z, forza W nella stella e rende impossibile la slice duale E32. Soltanto la condivisione resta per la tripla F split.

- **C437:** chiuso anche il ramo condiviso e quindi tutta l’unica tripla con F split, p6+≤4 e sei wedge veri/attivi. La frontiera con due coefficienti interni usa il rapporto delle due diagonali dopo annullare w e z; con coefficiente zero manca l’incrocio e⊗d. Resta F duale nonsemisemplice C361.

- **C440:** ripreso il residuo nonsemisemplice C361. Se le cinque coppie sono indipendenti, nessun riuso Q è impossibile per un difetto netto di flattening, due eccedono il rango; con un riuso il piano U è precisamente un grafo sul piano delle due direzioni incrociate, con r₁ℓ₂≠0. Resta escludere questa normale e le famiglie dipendenti.

- **C446:** chiuso l’intero residuo duale con cinque coppie indipendenti: due separatori polinomiali esatti verificati danno gap 4kst o 4qstu(qst−2); per k=0 il pairing ciclico impone qst=2/3, e per st=0 una pura compressione forza cubica nonzero. Restano solo famiglie dipendenti.

- **C447:** nel residuo duale con due difetti, pencil 4×4 esplicito commutante. Una compressione di diagonali da 5 a 4 impone una direzione semisemplice non scalare; ciò esclude bc≠0 e nel resto forza tre coppie sul blocco Jordan e due disgiunte su Q.

- **C448:** chiuso il residuo nonsemisemplice λ(n)=0 senza ipotesi di indipendenza. Tre cubi su un binario possono cancellare al più una direzione che vede n, per Vandermonde delle cubiche. Poi n²=0 annulla tutta la relativa uscita, incompatibile con Pn=n. Con C437/C361/C186, p6+≤4 con unica eccezione tripla e sei wedge veri/attivi è escluso su ℂ.

- **C449:** nuovo e2: su ciascun F locale 3D p6+≤4, i cubi vedono al più una retta del radicale. La direzione che non vedono forza entrambe le uscite eccezionali nel radicale, dunque vieta ogni tripla. Restano solo due binarie+quattro cubi locali (h=1).

- **C450:** e2 locale regolare escluso anche con due binarie: i nonordinari muoiono su F×D×D; le quattro coppie diagonalizzano la moltiplicazione su D/R, ma n(E21−E32) è una classe nonzero nilpotente. Resta locale a compressione quadrato-zero.

- **C451:** escluso anche il locale quadrato-zero e2. Le due binarie muoiono su s^⊥; le quattro gambe accoppiate hanno span 4 su s^⊥ e costringono [F,K] nella sola s. La voce (3,2) di [E12,k] rende impossibile il quarto vettore k.

- **C452:** e2 duali×campo: esclusi h_out=0, h_out=1 con due binarie (la slice I simmetrica allinea i kernel), e a h_out=2 la partizione 3 duali+3 campo (due binarie forzate, β_P puro, difetto impossibile).

- **C454:** nuova barriera e2 duale 4+2: β_P,β_n pure impongono entrambe le famiglie ordinarie in supporti 3D, via punti a prodotto del grafico nilpotente. Una sola eccezione campo + cubo non può allora dare l’incrocio β_Q, né binaria né tripla. Esclusa una binaria duale isolata.

- **C457:** e2 split con uscite in F e un idempotente puro, escluse tutte le due direzioni indipendenti sul piano degli altri vertici (non solo gli assi). Sul kernel dim2 la prima tripletta è iniettiva per quad+cubica; le due triple finiscono entrambe sul blocco interno, perdendo il ciclo vero.

- **C458:** e2 split h_out=0 escluso integralmente. Pura slice di rango4 dà K=O₃ e obbliga un aggiornamento a vedere I₃ da O₃ pur giacendo in I₃; nodi proporzionali perdono il ciclo. Resta h_out>0.

- **C461:** tassonomia e2 split per h_out≥2: tre assi, un piano coordinato con asse isolato, oppure tre assi e un quarto nodo silente (unica relazione di uscita). I casi a quattro nodi tutti attivi in posizione generale non possono dare una slice centrale rank1.

- **C462:** e2 split nodo silente doppio: se entrambe le eccezioni lì, una pura slice rank4 lascia a un solo aggiornamento rank1 un blocco rank2. Se silenti tripla+cubo e l’altra eccezione è al doppio asse, i blocchi quadrati nulli vietano il misto pieno.

- **C463:** e2 split h_out=1, sei nodi distinti su conica apolare liscia: due binarie impossibili. Con una binaria la correzione delle medie ha covettore tangente esplicito al suo nodo, da un residuo doppio; è sulla retta stessa se il nodo binario è un asse.

- **C464:** chiusa tutta la conica liscia e2 split h_out=1 a sei nodi distinti. I quattro ordinari impongono che un nodo eccezionale sia un asse; la formula del residuo allinea le medie allo stesso asse; i due quadrati nulli vietano il blocco misto nondegenere.

- **C465:** sottoramo conica riducibile: se quattro nodi localizzano la relazione, la retta lunga deve contenere un solo asse; entrambe le eccezioni lungo quella retta sono impossibili (saturazione della pura slice e blocchi quadrati).

- **C466:** conica riducibile bilanciata 3+3: ogni componente con un solo asse non comune forza tre visibili nonassi e variance che si valuta in p. Se p è asse, entrambe le eccezioni triple sullo stesso componente; se non lo è, G resta sul piano dei due assi.

- **C469:** e2 h_out=1, due triple nonassi la cui corda contiene esattamente un asse: tutto escluso, anche variance non allineata. La slice ortogonale ha rank4 (kernel forzato) o rank3 (le due centrate condividono la stella e resta un solo blocco interno, incompatibile con w²).

- **C470:** e2 h_out=1, binaria+tripla su corda con un solo asse: se la binaria partecipa alla sua espansione, escluso per fattore comune w. In particolare si escludono le eccezioni su componenti distinte nel caso riducibile bilanciato con una binaria.

- **C472:** corda e2 con due assi, due triple e G sulla corda: il doppio difetto ordinario è impossibile. Se entrambi i kernel intersecano ker w in dim2, si devono avere K=L=R, U₁=U₂=R e w esterno; resta completare questa normale.

- **C473:** chiuso anche il residuo C472 K=L=R. Le quattro coppie esterne si scindono, o l’unica coppia residua vede solo un arco opposto; sul ciclo corretto tutto muore. Resta dim K=2 con w nonzero su K oppure duale.

- **C474:** nella corda a due assi con due triple, nemmeno un singolo difetto ordinario sopravvive. Una K dim≥3 darebbe un puro X in K, mentre entrambe le centrate ignorano X; la sola variance non può produrre la sua vera slice Y.

- **C475:** vincolo generale per tutte binarie, e≤dim(rad F)+2·dim(uscite esterne che annullano il radicale). Su ann delle direzioni invisibili tutte le correzioni spariscono; la slice traccia porta il bound e, a saturazione, simultanea diagonalizzazione.

- **C476:** locale h_out=0 chiuso per ogni e: i nodi nonbinari aggregano in un solo prodotto e servono ≥4 binarie. Nel regolare la pencil radicale 2+1 è fuori diagonale; nella compressione il rango della slice o l’alternanza sl₂ escludono.

- **C477:** anche F duali×campo h_out=0 è interamente escluso per ogni e. Due binarie radicali sono necessarie; i conteggi e3/e4 danno una pencil fuori diagonale o kernel iniettivo impossibile, e≥5 ha una sola wedge contro contrazione Cartan rank4.

- **C478:** split h_out=0, e≥5 escluso dall’alternanza offdiagonale. Per e4 le due ordinarie sono esattamente sui due triangoli; f che spegne due/tre triple impone corde con uno/due assi. Senza assi resta un quadrangolo esplicito, non un profilo generico.

- **C479:** chiuso e4 split h_out=0. Il supporto comune dei centrati impone una forma univoca alle due coppie in una slice con due nodi spenti o tre nodi spenti; i due profili sono incompatibili, e tutte le configurazioni di corde ne forzano una collisione. Resta e3 a difetto zero split.

- **C480:** e3 split h_out=0, chiuso il caso dei tre nodi eccezionali indipendenti. Una slice isolata rank4 forza il piano interno, e le omissioni devono coincidere; nel caso dei tre assi i tre riusi delle coppie sono il triangolo, perdendo il ciclo vero.

- **C481:** e3 split h_out=0 esclude anche i nodi ripetuti. Il singolo centrato su una slice pura forza tre coppie esatte; il blocco esterno non è compatibile con le due centrate ripetute. Rimangono tre nodi distinti sulla stessa retta coordinata.

- **C483:** chiuso l’ultimo h_out=0, e3 split con nodi collineari. Fourier delle triplette dà sei cubi su un kernel; indipendenza di Veronese forza tre direzioni ciascuna due volte, e i tre grafi possibili violano i due quadrati veri. Così ogni profilo p6 tutti veri/attivi con h_out=0 è escluso su ℂ.

- **C484:** e3 h_out=1 su piano coordinato con Q pura: almeno due triple (le binarie sul kernel invisibile appoggiano solo w). Con tre nodi tripli distinti, Fourier forza tre coppie ordinarie indipendenti e w nonzero su entrambi i kernel.

- **C485:** due triple su assi puri con variance rank1 che vede il terzo: K∩ker z e L∩ker z hanno dim≤1, obbligando z simultaneamente entrante/uscente 3. Escluso anche il silente triplo di soli cubi C461.

- **C487:** 46 nuovi decuple chiusi esattamente (162/306 in unione), dall’involucro saturo di una Koszul piena con gap0/1; grado pari/non mediano. Minori rank1 forzano coordinate o separano componenti, auditate in interi/razionali.

- **C491:** p7 F2 e2+cubo, h_out=0: F duale escluso dal pairing rank6; nel split due nodi con eccezioni distinte si riducono a C335, perché il cubo è puro su F e scompare dalle slice D.

- **C492:** p7 F2 h_out=0 a tre nodi distinti escluso. Due slice isolanti rank7 forzano kernel coniugati; rapporti Fourier o determinanti skew/sim impongono nodi speciali, incompatibili con i pesi centrali di Lagrange. Resta il nodo doppio di entrambe le triple.

- **C493:** p7 F2 h_out=0, due triple sul piccolo Q impossibili: β_P pura scinde le ordinarie in tre interne e due esterne, che non possono generare la famiglia traceless 3D di slice r∈sl₂ sul blocco esterno. Resta ripetizione del nodo grande P.

- **C501:** p7 F2 e2 nonalgebra con tre autovalori distinti, nessuna binaria: la slice pura forza il nodo triplo a un autovalore e i due momenti del Lagrange binario obbligherebbero altri due autovalori a coincidere.

- **C502:** p7 F2 nonalgebra regular Jordan3 chiuso. Il centro cubico impone due binarie; il grafico nilpotente forza le cinque gambe ad annullare N² e dà la pencil commutante I,N,N² su dim4 senza semisemplici non scalari, incompatibile con compressione 5→4.

- **C503:** p7 F2 doppio P, i kernel sono grafici sopra piani nondegeneri di sl₂, non solo dim2. Fourier sceglie cappi o basi scambiate; W dim2 già impossibile, W dim4 impone intersezione nulla.

- **C510:** p7 F2 doppio P, escluso W dim3: un r nel doppio kernel dà le stesse relazioni dallo skew e dalla cubica. La slice aggiunta h risolve il piano interno, e le coppie non possono produrre il ciclo. Resta W dim4 con kernel disgiunti.

- **C530/531:** tre decuple ulteriori chiusi esattamente (139,164,113): sostituzione con punto forzato, proiettori collegati per span riga in Q e due involucri Koszul complementari. **288/306** residue certificate; 18 aperte; non è rango 22 globale.

- **C535:** Jordan(2)+1 p7 F2 nonalgebra con una binaria: tripla sul nodo piccolo chiusa. La slice pura confina un vettore del kernel nell'inviluppo isotropo ⟨N⟩+Y, cubica e quadratica spengono il centrato e forzano N; a quel punto la binaria avrebbe nodo spettrale sbagliato.

- **C536:** nuovo metodo anchor a due lati, dopo auditor separato: chiusi i decuple 206 e 254. La base duale di una formula ≤9 dovrebbe dare anchor massimali; i rettangoli off-block li costringono in un iperpiano grazie ai quadrati di Veronese dei generatori. **290/306** residue chiuse, 16 aperte.

- **C538:** profilo Jordan(2)+1 p7 F2 nonalgebra con qualsiasi binaria ora interamente chiuso su C. Al nodo grande il confronto Fourier forza r,s nella stessa copia ⟨h,N⟩; la slice pura rank3 e la slice opposta costringono due gruppi di gambe destre necessariamente indipendenti a condividere Y₁^*. Restano due triple nonassi.

- **C540:** Jordan(2)+1 due triple: N non appartiene a nessun kernel comune per qualsiasi profilo; impossibile che tutti e quattro i Fourier annullino N. Nel residuo silente le due slice isolanti forzano un piano invariante, e anche all'autovalore collidente −1 il Jordan rende la forma simmetrica degenere. Resta almeno una forma centrata visibile su N.

- **C543:** nuovo test per residui di anchor nonconcisi: se m=dim proiezione e R limita le direzioni simultaneamente diagonalizzabili nel blocco spento, lo span dei generatori proiettati ha dim≤m−1+R. Per R=1 i generatori devono direttamente generare Z; un solo quadrato nella span dei minori elimina l’anchor.

- **C548:** almeno un Fourier visibile su N costringe entrambe le famiglie ordinarie a essere indipendenti già su D0. Con due triple visibili, le rette dei kernel proiettati sono autorette della coniugazione: h, X₁, Y₂ o il piano collidente ⟨X₁,Y₂⟩. Nel ramo h due diverse forme esterne centrate sono necessarie.

- **C549:** 203 e 294 provati esattamente dal singolo quadrato nella span dei minori, con audit indipendente di tutti i minori delle slice, copertura e rami eccezionali. **292/306** residue chiuse; 14 aperte.

- **C558:** Jordan(2)+1 con due triple visibili: escluse le autorette pure X₁,Y₂. Le slice su tutto D forzano un kernel comune quadrato-zero; la cubica derivata rende comune il piano centrato, poi i gruppi 3+2 condividono una gamba destra contro indipendenza. Restano h e il caso misto a collisione, più una sola tripla visibile.

- **C561:** decuple 263 provato con 12 witness di un solo quadrato e audit esatto dell'atlante a 7 strati. **293/306**, 13 residue. Il pilot costruttivo reweight (C552/C554/C556) e completazioni flessibili (C553/C555) non ha prodotto una rank22.

- **C563:** anche l'autoretta h nel ramo Jordan(2)+1 a due triple visibili è impossibile. L'uguaglianza delle due righe sul quoziente si solleva alle forme indipendenti su D, dove i diversi rapporti spettrali forzano due scarti diversi sul medesimo N. Resta solo l'autoretta mista a collisione, o una sola visibile.

- **C564/C565:** 212 provato globalmente nel chart da un pivot unitario e da due righe che rendono sempre lo stesso quadrato, senza atlante. **294/306**. Il criterio algebrico generalizzato rimuove persino la necessità di concisione residua tramite una pura potenza nella span dei minori e il lemma C543.

- **C567:** chiusa anche la retta mista alla collisione Jordan(2)+1 con due triple visibili. Il rapporto cubico delle valutazioni sui due kernel è t_i³; i due t_i sono opposti, dunque le due cancellazioni cubiche forzano l'annullamento individuale. Resta esattamente una tripla visibile su N.

- **C568:** chiuso l’intero profilo Jordan(2)+1 nonalgebra p7 F2 e2+cubo. Nell’ultima classe una tripla sola vede N: la slice che la spegne è ordinaria sulla riga N, invisibile su D0 ma non su D. L’indipendenza delle cinque gambe su D0 rende impossibile il salto. Resta nonalgebra solo la diagonale a tre autovalori con due triple.

- **C569:** nel diagonale nonalgebra p7 con due triple, due isolanti invertibili, kernel piani e coniugazione semplice sono impossibili. Gli archi reciproci forzano due unità opposte in uno stesso blocco 2×2; una compressione 5→4 non può coprirle e in più la diagonale distinta e il secondo blocco scalare di dimensione2.

- **C570:** senza spettro semplice, nel caso diagonale con due isolanti invertibili e kernel piani la sola collisione residua è uno spettro di coniugazione γ{1,ω,ω²} e due rette di ciclo reciproco, almeno una mista. Il rapporto cubico delle valutazioni su r e sulla coniugata forza λ³=1; i parametri centrali residui sono espliciti.

- **C572:** 149 provato con il criterio della potenza pura anche nonconciso. Quattro minori di ordine3 con coefficienti ±1 danno x₃³, e due righe ripetono lo stesso covettore nei due archi osservati. Totale **295/306**, 11 aperte.

- **C573:** diagonale nonalgebra p7, F con traccia nondegenere, due isolanti invertibili e spettro semplice ora chiusi **senza assumere dimensioni dei kernel**. L'errore dei tre medi sul diagonale impedisce J nei kernel; le proiezioni sono piani reciproci, e il blocco scalare residuo δ forza o kernel puri o quattro coppie esterne disgiunte. Resta collisione/f_i singolare/traccia degenere.

- **C574:** diagonale p7, F trace-nondegenere e isolanti invertibili: con qualunque kernel, resta solo la collisione a 3-ciclo genuinamente mista C570. Se una δ è zero, si confrontano i due sollevamenti coniugati che hanno identica coordinata diagonale J e quindi cubiche vere uguali; anche lì λ³=1. Sopra R con tre autovalori reali questo regime è interamente chiuso.

- **C575:** quando i tre nodi coincidono coi valori spettrali nel diagonale p7, sopra R con tutti e tre gli autovalori reali e F nondegenere il profilo è escluso. Sopra C sopravvive soltanto l’asimmetria dim3/2, un solo kernel contenente J e proiezioni nei due rettangoli opposti; con J in entrambi è C333.

- **C576:** tre nodi spettrali e F nondegenere impossibili anche su C. Nell'asimmetria C575, la relazione unica fra le sinistre vive in un solo nodo; sollevare lungo J sopprime le contaminazioni. Un ciclo impone una collisione incrociata e il blocco misto 2×2 richiede più matrici indipendenti dei posti del suo nodo.

- **C577:** chiuso su C anche il diagonale p7 con esattamente un nodo spettrale condiviso da una tripla (F nondegenere). La singolare ha δ=0, l’altra δ≠0; le due cubiche coniugate escludono perdite sui kernel e forzano la radice pura comune. Le sole due ordinarie attive non possono dare la sua slice fuori diagonale. Resta il 3-ciclo di C574 o traccia degenere.

- **C578:** il passaggio a un complemento diagonale J arbitrario elimina l'ipotesi trace-nondegenere da C573–C577. Nell'intero diagonale p7 F2 nonalgebra resta solo la collisione a 3-ciclo di C570/C574; il profilo trace-degenere è escluso perché nel residuo il determinante della traccia è nonzero.

- **C579:** il 3-ciclo residuo del diagonale p7 si restringe a **un solo punto spettrale**: z=−1, nodi 1,−1,0, autovalori 0,±i√3, pesi −3,−3,9 e uno specifico orientamento Fourier. I due blocchi 2×2 devono condividere nodo, ed entrambi devono permettere la collisione del nodo −1 del diagonale; altrimenti una retta mista forzerebbe J∈F. Il nodo triplo resta aperto.

- **C580:** chiuso l’intero p7 F2 **nonalgebra**, e2 e un cubo, su C. Al singolo punto spettrale diagonale residuo il prodotto delle due derivate cubiche è quattro volte troppo piccolo nei due supporti possibili. Controllo esatto in Q[ω]. Restano F algebrica e altri profili: nessun lower bound globale rank22.

- **C584:** W4 doppio P attivo, parametri geometrici espliciti dai piani Fourier e nuove condizioni di commutazione sul blocco delle 2 coppie Q. Il minimo rilassato C582 tende a un M con due singolari quasi nulle; C583 cerca la formula vera con gauge sul blocco P, nessun risultato esatto fin qui.

- **C590:** W4 doppio P in carta φ,ψ invertibili: le 3 coppie P-only sono ricostruibili da una cubica sul cono rank-one della slice K²×(R+X), senza gauge GL3. I tre parametri sono esatti: 0,∞,−c₁/c₂ per due cappi, oppure 1,ω,ω² per lo scambiato. Niente formula nei pilot.

- **C591:** due cappi W4: nelle coordinate naturali su X×Y, S_P è B⁻¹−diag(h) e il suo supporto è un matching (al più un posto per riga e colonna). Se i due piani proiettati in R coincidono, già un kernel di tipo cappio è impossibile (nella carta φ,ψ invertibili). Restano piani diversi e strati singolari.

- **C597:** 265 e 268 chiusi esattamente (retta + punto su ciascun chart; audit C592/593/595/596 di tutti i minori, dei complementi e dei quadrati). **297/306** residue chiuse, 9 aperte.

- **C598:** chiuso su C il matching diagonale pieno nel doppio P W4 con due cappi e mappe esterne invertibili. L'allineamento di un asse fa vedere al posto star solo l'altro modulo esterno; il ciclo misto vero è un covettore isotropo, ma l'unica gamba candidata è la normale nonisotropa di un piano sl₂.

- **C599:** doppio P W4 due cappi invertibile, **qualsiasi B diagonale** è impossibile. Dopo l'allineamento di un asse, la slice P separa i due moduli; il solo fattore sinistro sul modulo allineato richiederebbe una destra pura lì, mentre la ricostruzione conica impone anche la normale dell'altro modulo. Restano matching puramente fuori diagonale.

- **C604:** due cappi invertibili W4, esclusi tutti i 00 a due archi e 01/10/11 a un arco con compatibilità sulla retta comune e traccia di sl₂; restano 00 a un arco e tre fasi a due archi.

- **C613:** chiuso il doppio cappio W4 con mappe esterne invertibili, inclusi tutti i matching antidiagonali (ricostruzione duale coniche + momenti di traccia su retta comune). Scambiati/singolari restano aperti.

- **C625:** chiusi tutti e 12 i punti cappio/scambiato W4 a estensioni invertibili, via concordanza della retta comune e due coniche; con C613 esclude almeno un cappio invertibile.

- **C627:** Ballard 276 chiuso su ℂ (298/306); audit separato del chart a 10 componenti, 31 test da minori/quadrati, 2 anchor residui espulsi con radicale lineare del luogo di rango uno.

- **C630:** escluse φ=0 o ψ=0 nel doppio P W4 senza ipotesi di tipo; quando una mappa ha rango 1, esattamente due dei tre nodi conici e la colonna canonica del terzo si annulla del tutto.

- **C634:** escluse TUTTE le mappe esterne singolari nel doppio P W4: il nodo mancante obbliga una retta fisica invariante per tutto sl₂. Resta in replay solo doppio scambiato invertibile.

- **C635:** chiuso integralmente p7 F2 h_out=0 e2+cubo, sette wedge veri attivi, sopra ℂ; C628/C631 esauriscono entrambe scambiate. Con C580 resta, per F2 della medesima firma, solo l’algebra con uscite centrali fuori F.

- **C636/C637:** nuovo h_out=1, doppia tripla: sul nodo grande tutti i kernel sono piani (contraddizione Gram–alternanza in dim3); sul nodo piccolo resta solo W4 con rank H_Q=3/una Q attiva (commutazione elimina W5 e rango4).

- **C638:** chiuso il nodo piccolo doppia tripla anche con h_out=1: il residuo ad una sola Q-attiva non può dare il blocco fisico R×X₀×Y₁.

- **C639:** quando il nodo grande è ripetuto da eccezione e cubo, la singleton Q ha un asse in X e uno in Y e i kernel sono piani, sia con binaria sia con tripla.

- **C640:** escluso anche grande P ripetuto da binaria+cubo con h_out=1: il complemento rango1 produce n nilpotente comune, il ciclo binario forzerebbe v=0.

- **C641:** per il grande P a doppia tripla con difetto, le rette centrali si riducono a 9 famiglie con radicale nonisotropo o grafici con due prodotti di tre scalari; rimane il collegamento al blocco fisico.

- **C644:** piccolo Q ripetuto da eccezione e cubo: U_P proietta con rango1 su entrambi X*,Y*; kernel piani con esattamente una retta pura ciascuno.

- **C646:** grande P tripla+cubo, W_P tutto interno (incluso dim2/rank2) escluso: le valutazioni R²×X/Y collassano le direzioni esterne a tre contro quattro.

- **C655:** Ballard 118, scambio delle 3 slice rank1 riduce a core shiftato rank6; due carte nonconcise escluse, due carte concise con termine comune fissato danno core rank5 da testare.

- **C658:** Ballard 118 chiuso (299/306): scambio delle 3 slice rank1, rank6 shiftato, poi sottrazione di una dyade forzata e kernel comuni impossibili nel rank5.

- **C665:** Ballard 239 e 258 chiusi con scambio di slice rank1 e kernel comuni impossibili nel core saturo; totale 301/306. 239 ha anche una seconda prova a commutatori.

- **C667:** Ballard 292 e 295 chiusi col core shiftato: iperpiano rank-one nella modalità 7D satura, e carta nonconcisa 295 con Koszul 22>21. Totale 303/306.

- **C673:** Ballard 0 chiuso: core shiftato nonconciso, estensione commutante e doppio scambio rank1. Totale 304/306; solo 115,119 aperti.

- **C677:** Ballard 119 chiuso con sostituzione a blocchi e tre ulteriori slice rank1 nella carta fissa; totale 305/306, resta solo 115.

- **C686:** Ballard 115 chiuso: coloop forzato, tre scambi rank1 e minore Koszul 16>15 det1. **COMPLETO 306/306**, tutte le 1.144.066 decuple della fissata Ballard S2fix sono rank10; ricompressione singola verso rank22 richiede almeno 11 prodotti, non è un bound globale.

- **C694:** doppia tripla P con difetto: i kernel sono disgiunti in W5 e, più in generale, se i quattro Fourier sono indipendenti.

- **C695:** doppia tripla P, anche con h_out=1: un asse esterno raw spento implica `rank(b_i|K)≤1` per irriducibilità fisica di sl₂; se α triangolare pieno e dim B=2, implica addirittura b_i|K tutti zero. Duale su Y.

- **C696:** doppia tripla P, se l’immagine raw di V ha dim4 allora b(K) non può essere tutto zero: il radicale contiene la media e i momenti simmetrici eν e ν² cadrebbero su due rette Fourier opposte. Con C695 esclude supporto tre e dim B=2 sotto un asse esterno spento.

- **C698:** quando rank b(K)=1 e im raw(V)=4, la retta nulla si parametrizza con λ e μ:t più radici cubiche: sulle due triple b²=(m+t)a, a²=(m−t)b; la proiezione fisica sl₂ ha spettro ±t.

- **C704:** lemma telescopico r(T)≥r(T')+rank(T_A)−rank(T'_A) per proiezioni solo sulle gambe opposte. È più largo dello scambio coi coloops; un taglio può far perdere ≥2 prodotti. C703 lo applica ai residui Ballard usando cadute intere esatte; C702 aggiunge il certificato quadratico in carta satura.

- **C708:** doppia tripla P raw(V)=4, un iperpiano senza ordinarie contraddice la stessa identità Gram–alternanza di C636. Di conseguenza dim B≥2 e, sotto un asse spento, rimane solo supporto 2 con β∥a₁+c a₂ e γ₃=0.

- **C710:** nell’ultima carta singolare di C708, le due ordinarie accoppiate collassano su V+P a un cubico tangente β²u; β|R è la normale al Borel fisico di x₀. Se le due triple raw rimangono di rango3, la loro retta comune dev’essere puramente interna R*.

- **C712:** chiusa la tripla debole nell’ultima carta con asse spento. Il wedge forza i Fourier della tripla piena a essere puramente interni; se β|X=0 resta un cubo Fourier nonzero, altrimenti il bidegree misto forza uv e non può cancellare i due cubi puri. Rimangono entrambe le triple piene con retta interna.

- **C713:** nell’ultima carta con due triple piene, β annulla necessariamente un punto singolare del cubico raw sul piano radicale N=ker a₃∩ker b₃. Sono al massimo due punti esatti: la media (λ=1) e un solo punto visibile se coincidono due rapporti Fourier. β non può annullare tutto N.

- **C714:** ultima carta singolare a due triple piene: Hessiana del cubico raw fissa β a scala salvo la carta media con due Fourier opposti. Nel punto visibile λ≠1 e μ≠0. In tutti i casi β deve vedere X: altrimenti il vettore radicale fisico è Fourier puro in ogni blocco e la sua derivata quadratica è sulla retta opposta a ℓ.

- **C715:** entrambe le centrali G_j delle ordinarie Q devono vedere x₀ nella carta C714. Se entrambe le B_j(x₀) nonzero, G₁(x₀)=G₂(x₀)=−γ e G₁−G₂ sul V è proporzionale a β; se una B_j(x₀)=0, il suo centro resta nonzero e determinato dall’ordine opposto.

- **C721:** se W=5 e risultano spenti sia un asse X sia un asse Y, λ=1 è impossibile: entrambe le ali dovrebbero usare la stessa media, da cui una retta comune fisica in K∩L contro C694. Restano due punti visibili distinti λ≠1.

- **C722:** in W5 con due ali raw spente, i due supporti ordinari devono coincidere (se distinti, tutte le sei gambe ordinarie interne starebbero in span(β,δ), dando K∩L nonzero). Le normali Borel allora coincidono e forzano y₀x₀=0.

- **C723:** C722 chiude in realtà tutta la carta W5 con **due** ali raw spente: stesso supporto e y₀x₀=0 danno cc'=−1, annullano sul R la combinazione duale delle b che dovrebbe essere la sua normale Borel nonzero. Rimane al più un’ala singolare.

- **C724:** la carta Hessiana piatta (λ=1, Fourier opposti) è impossibile: dal coefficiente di m si forza la terza dyade cubica a contenere s, quindi su s=0 un cubico binario squarefree dovrebbe avere una radice doppia. β è sempre la retta Hessiana determinata da U. In W4 con entrambe le immagini raw unilaterali 4D, due ali spente condividerebbero β, poi la contraddizione C723.

- **C725:** λ=1 escluso anche con una sola ala spenta raw 4D. Nella carta Hessiana nonpiatta, il coefficiente della media obbliga `a₃b₃∝(A(x−y)+s)(B(x−y)+s)`; sul primo fattore il cubico dovrebbe essere divisibile per y² ma ha coefficiente x²y nonzero. Resta λ≠1 al suo unico punto visibile.

- **C726:** COMPLETA l’ala singolare raw 4D nel doppio P e2+cubo. λ=1 chiuso C725; per λ≠1 il punto visibile dà due quadrati nonproporzionali (minore esatto ∝t), e t=0 un quadrato richiesto con derivata nonzero. Restano raw unilaterali ≤3 o ali iniettive, nessuna tesi globale rank22.

- **C727:** impossibile anche un’intera ala raw zero, senza limiti su W: A_X ha rango2, forza b(V) al più una retta; sulla sua iperpiano sl₂ traceless l’azione fisica dovrebbe entrare in uno span di dim≤2 contenente I. Rimane solo rank raw(X)=1 con im raw(R+X)≤3.

- **C728:** anche nella carta raw unilaterale ≤3, dim B≤1 è impossibile. Il rango1 di S è un proiettore su un r₀ nonisotropo, così U è un Lagrangiano: due blocchi pieni danno un volume raw incompatibile, due rette danno un cubo Fourier sull’asse X che dovrebbe essere zero. Rimane dim B=2.

- **C729:** se im raw(V)=2, la cubica raw nulla rende S simmetrico, e i tre quadrati ordinari devono essere dipendenti. Supporto tre impossibile; supporto due forza una matita pura fuori diagonale p=r=0 sul piano interno a₁−a₂,a₃. Rimane solo questa carta raw 2D.

- **C731:** raw(V)=3, supporto α tre completamente impossibile. La derivata della relazione sui tre quadrati ordinari in α dà z costante; il loro span non contiene il quadrato della retta raw di K. I g ordinari starebbero allora in A, e due wedge coi supporti che si toccano in una sola retta non possono dare la vera alternanza decomponibile.

- **C732:** in raw≤3 e supporto α due, Type I interamente esclusa (una riga raw nulla renderebbe la normale Borel nonisotropa). Per Type II restano le carte simmetriche e alcune skew: l’esclusione skew richiede controllare β∈U* e il caso prodotti raw nulli.

- **C732 corretto:** nella Type II skew, β appartiene necessariamente alle forme raw U*, r₀ è nilpotente, e il cubico raw deve avere fattore β ma non essere zero. I casi cubico nullo hanno H senza radicale comune e wedge raw zero, da cui contraddizione.

- **C733:** Type II skew raw3: la decomposizione mod U* elimina i misti e forza F_raw∥β·w·g₂₀, due fattori esattamente lo skew. Il wedge ordinario e il wedge raw condividono β,g₂₀, che quindi sono entrambe forme interne e generano il piano ann(r₀).

- **C734:** il pencil a cubico raw ∝XYZ, con fattori indipendenti e tutte le coordinate raw nonzero, ha forma esatta a=(1,p,q), b=(1,p/q,p), seconda tripla con ciclo in b. Resta risolvere bilancio/H e le carte coordinate nulle.

- **C735:** C734 con stessa orientazione, i momenti H(Y,Y),H(Y,Z),H(Z,Y) impongono p²+q²+1−pq−p−q=0; se il determinante è nonzero i rapporti dei pesi danno t²=t³=−λ e λ=−1, vietato.

- **C739:** il pencil Type II ha due identità fisiche nuove, radicale e Gram (3dτ=K(Hxy+Hyx), 2K²=9d²Hzz). La famiglia razionale opposta trovata in 12 specializzazioni è esclusa simbolicamente: la differenza Gram è un prodotto nonzero. Unicità generica non ancora provata.

- **C744:** chiusa tutta l’ala singolare raw2. I due ordini con i vettori x₀,x₁ forzano le centrali P a zero su x₁ e relegano C_raw(x₁,x₁,Y) alle Q inattive su x₀; il nilpotente fisico N duale a u deve invece mandare x₁ nella retta x₀ attiva, assurdo. Rimane esclusivamente rank raw(X)=1 e im raw(V)=3 sotto un asse spento.

- **C746:** raw3 Type II simmetrica con cubico raw nonzero impossibile. La fisica impone F=β²L con β,L interne, e la forma Gram raw separa la media: λ≠1 forza entrambe le quadratiche polarizzate nulle su xvis, λ=1 un termine u²v che non può cancellarsi.

- **C747:** chiusa anche Type II simmetrica raw3 con F=0. La differenza delle due 3-forme contiene il supporto 2D della differenza Gram; questo rende invariato il rapporto alternante²/determinante in dim4, mentre raw=6 e fisico=−2. Resta soltanto Type II skew nonzero C733 quando un’ala è spenta.

- **C748:** Type II skew con fattori raw dipendenti: se le sei valutazioni sull’asse X visibile sono tutte nonzero, i momenti H e Ω fanno d³=1 lungo le due terne centrate e quindi F=0; anche due modi puri falliscono. Restano coordinate nulle o fattori indipendenti.

- **C749:** chiude anche tutte le carte F=β·w·L con fattori dipendenti e coordinate raw nulle sull’asse visibile. Due mobili→riga H incompatibile con β; uno mobile→alternante² 4/9 contro −4/3 di Gram. Con C748, il cubico residuo ha obbligatoriamente tre fattori indipendenti.

- **C750:** nel cubico indipendente, due raw attivi sull’asse per tripla impossibili senza genericità: alternante rad dà F²=D², Gram vero impone F²=−3D². Restano uno o tre attivi per tripla (più eventuale tripla con prodotti nulli da trattare separatamente).

- **C751:** nel cubico indipendente, chiuso anche il grado uno sull’asse Y e la tripla con prodotto raw nullo. Con C750, tutti e sei i fattori raw devono vedere Y; restano zeri nelle altre coordinate o la carta generica C734.

- **C755:** generico C734, orientamenti opposti: chiusa tutta la carta via pesi reciproci. Il sistema 5×6 di momenti+radicale fisico ha kernel (q,p,pq;p,pq,q), e su esso h_ZZ=0 e ∏x=∏y, entrambi impossibili. Restano orientamento uguale e le coordinate nulle.

- **C758:** chiuse tutte le coordinate raw nulle fuori Y. I tre triangoli con zeri riducono a un fattore comune Y; i pesi reciproci risolvono entrambi gli orientamenti, incluse b=d=−1 e d²−d+1=0. Resta solo il pencil generico senza zeri a orientamento uguale.

- **C762:** COMPLETA l’esclusione di tutte le ali raw singolari nel doppio P e2+cubo con difetto: nell’ultimo pencil equilatero, bilancio raw forza reciprocali A±Bωⁱ, poi il radicale vero ha difetto esatto ∝B D V² nonzero. Restano entrambe le ali iniettive (oltre altre firme), non un lower bound globale rank22.

- **C763:** la chiusura delle ali singolari elimina automaticamente W≤3: i due pairing di K obbligano raw(X) in un annullatore di dim W−2. In W4 raw(X),raw(Y) sono esattamente gli annullatori e la loro intersezione ha dim K∩L; quattro Fourier indipendenti ⇒ X⊕Y identifica tutto W4.

- **C764:** COMPLETO doppio P con due triplette e difetto. Dopo C762, le 7−W righe del kernel raw sono indipendenti nella slice P e annullano X; quindi H|D×X ha rango ≤W−4, contro la bilineare raw invertibile in dim5 (restrizione W4 di rango≥3). Restano i nodi ripetuti eccezione+cubo e le altre firme, non rank22 globale.

- **C765:** Q piccolo tripla+cubo raw3, singleton P ha proiezioni esterne congiunte rank2: se rank S_Q≤2 allora il raw Q è puro esterno, e le due Q-only non possono coprire la riga+colonna fisica 3D che le P-only e le eccezioni non vedono. Resta dimostrare la condizione sul rango per le carte con proiezione interna.

- **C766:** Q tripla+cubo raw3, singleton P con assi congiunti rank2: C644 forza due direzioni raw Q pure, e il caso tutto esterno è C765. Rimane esattamente un covettore interno, tre Q-active e due P-only, con le restrizioni Q ai piani fissate da span(a,c) e span(b,c).

- **C767:** P grande tripla+cubo raw3 e W_P∩R*=0: esattamente due Q-active, tre P-only; le ali raw P hanno ranghi (1,2) o (2,1) e tutte le cinque ordinarie sono P-attive. La disuguaglianza di rango sul kernel raw esclude somme grandi, la riga+colonna fisica esclude entrambe singolari.

- **C768:** chiusa tutta W_P3∩R*=0 per la tripla+cubo grande. Un asse raw P spento uccide le P-only; la singleton Q fa sì che tutte le b_Q|Y coprano al più una retta, mentre z x₀ percorre due dimensioni. Restano covettori puri interni o W_P dim2/rango1.

- **C769:** grande P tripla+cubo, W_P∩R*=1 e tre Q-active: una retta comune n∈K∩L forza Γ=δ=1, n semisemplice, e la slice ordinaria n−P è puramente fisica a rango2. Il singleton Q deve allineare precisamente entrambe le ali sull’autoretta −1; una P-only è la dyade interna off-diagonale.

- **C770:** chiusa tutta la carta grande P tripla+cubo con W_P∩R*=1 e tre Q-active. Dopo l’allineamento C769, Fourier su R′ ha rango≤1: rango1 rende simmetrica la seconda P-only ma non la prima; rango0 lascia scoperto E₂₁×x₁×Y.

- **C771:** tripla+cubo grande, W_P2/H_P1: esattamente quattro P-active (un misto), una Q-only. Il singleton Q deve vedere gli assi fisici x₀,y₀ che le ordinarie non vedono; entrambi hanno cubica raw P nonzero. Resta compatibilità con H_P simmetrica o skew.

- **C772:** chiusa tutta la tripla+cubo grande W_P≤2. Sym H_P dà due gruppi semisemplici ±1: i due blocchi esterni incrociati dovrebbero essere proporzionali. Skew H_P, determinanti sul R e sul 5D danno u_X·v_Y=0, contro le due rette kernel allineate dal singleton.

- **C773:** grande P tripla+cubo W_P3: K∩Y=L∩X=0 per due momenti del singleton; rank S_P5 impossibile. A rank4 resta soltanto (x,y)=(1,1), W_P∩R*=1, tre P-only, un misto e un Q-only non attivo su n−P. Ramo rank3 ancora (1,0) o duale.

- **C775:** grande P tripla+cubo W_P3, rank S_P3 chiuso. L’asse Y raw zero e k=E₁₂ in K forzano entrambi i due slot della slice pura n−P, con uguale rapporto −2/(1−ω) via colonna k. Sul pairing esterno essi devono invece avere rapporto −2. Resta soltanto rank S_P4 e due Q-active.

- **C776:** rank4 residuo grande P: se il misto partecipasse a n−P, il singleton si allineerebbe all’asse − e le raw K/L pure imporrebbero U,V sul settore +; gli assi − diventerebbero kernel ordinari puri, assurdo. Quindi i due indici di n−P sono entrambi P-only.

- **C778:** COMPLETO grande P tripla+cubo con difetto. Nell’ultima rank4, il pencil S_P+tβ_- non può perdere rango eccetto t=−1, quindi separa esattamente le due dyadi −. La disuguaglianza di supporti forza le altre due nel settore +; il vero termine incrociato E₂₁,x_+,y_- resta scoperto. Rimane il nodo piccolo Q eccezione+cubo.

- **C779:** nel Q piccolo ripetuto, una retta comune n∈K∩L con raw Q tutto spento è impossibile (il singleton P avrebbe valori 0,t,−t, e la traccia n²· forza il fattore corrispondente a zero identico). Quindi raw Q puro esterno ⇒ rank S_Q≤2, raw Q con un asse interno ⇒ rank≤3.

- **C782:** Q piccolo H_Q rank1: Q-only puro reverse dell’asse opposto; nella binaria il raw sulla coppia visibile è esattamente 3γ x²y con γ²+γ+1/3=0; nella tripla i due misti sono entrambi nonzero. Con assi indipendenti del singleton P, la binaria richiede un supporto ordinario β nonpieno.

- **C783:** in Q rank1 e U_P∩R*=0, tutte le cinque sono P-active e i supporti puri X*,Y* della slice P sono le rette corrispondenti x_H*,y_H*. Il tentativo di applicarlo a una slice interna raw nulla richiede ancora di controllare le due rotazioni ordinate con g esterno.

- **C784:** con singleton a un asse misto e n interno in un solo kernel, raw Q spento, il pencil n−aP può ridurre il raw P a una dyade fuori da entrambi i supporti, dando slice fisica residua rank6. In un solo kernel resta una rotazione ordinaria noncentrale, quindi non basta per escludere.

- **C785:** Q piccolo H_Q rank1, singleton P con un asse misto chiuso. L’unico Q-active reverse fa K⊂R+Cy₀ e L⊂R+Cx₀; le rette interne sono la stessa covariante pura del singleton, e C779 la vieta. Resta rank1 con assi P indipendenti.

- **C786:** Q piccolo con raw puramente esterno, singleton a un asse misto chiuso in entrambi i tipi. S_Q non può annullare tutta Y a sinistra o X a destra: il pairing fisico sarebbe rank2 ma il raw di quella ala rank≤1. Quindi emerge la retta interna comune vietata C779.

- **C787:** COMPLETA tutta la carta singleton P con un asse esterno congiunto misto nel piccolo Q ripetuto. I kernel di S_Q si scindono come kernel raw (o v) sul lato + asse puro; ne deriva una retta comune interna invisibile a Q, vietata C779. Restano solo assi P congiunti indipendenti.

- **C788:** Q rank1, singleton a due assi indipendenti: Schur esatto impone Ĥ=[[0,1],[−λ,0]], determina il Gram fisico delle due forme interne e i lifts P-only su X_S/Y_S. Due formule sui covettori off-diagonali obbligano λ≠−1 e entrambe le forme interne nonzero.

- **C789:** Q rank1 assi indipendenti: i due kernel delle P-only obbligano r_u superiore/r_v inferiore. Le quattro pure cubic costringono F,G a due differenze delle tre raw singleton e le due componenti diagonali nonzero; nella tripla+cube entrambi i supporti sono propri, con uno slot a centro zero fuori supporto ciascuno.

- **C790:** COMPLETO piccolo Q con rank H_Q=1, binaria o tripla+cubo. Una sola rotazione sopravvive in un blocco 3×3 residuale con 4 dyadi; otto certificati Gröbner esatti e i tre residui esclusi da determinanti 24, −8, −4. Rimane H_Q≥2 per questa firma.

- **C791:** rank H_Q2 puro esterno, rank S_Q2 escluso dalla frontiera 3D C765; unico residuo rank S_Q1 è binario, con S_Q=y_S*⊗(x_S*−τ y_H*) e tilt di una direzione nel blocco a una rotazione. Normalizzati raw e centri, carta non ancora esclusa.

- **C792:** COMPLETO anche H_Q rank2 puro esterno. Nella binaria rank S_Q1, u_b è imposto dai due ordini con k ripetuto e la restrizione a una rotazione ha 4 pivot più uno scarto Schur sempre nonzero. Rimangono soltanto Q con una covariante interna (binaria rank2 e tripla raw3).

- **C793:** binaria Q con v_R≠0: le pure cubiche separano coppia accoppiata (radici uguali) e incrociata (opposte). Nella prima, H_P torna discreto/triangolare, e proiezioni P-only esplicite danno un blocco 2×4×4 a rank≤3 senza alcuna variabile ordinaria.

- **C794:** nella binaria Q interna con rette incrociate, entrambe le covarianti singleton sono triangolari superiori. Il Gram esclude uno dei due orientamenti e forza ξ=3κ nell’unico superstite; nessuna chiusura ancora.

- **C795:** nella binaria interna corrispondente, le due frontiere del blocco a una rotazione impongono a·u(r)=9A e b·w(r)=−9A al centro nonzero invisibile. Altri due ordini legano le entrate fuori diagonale di r a Z=A+r₁₁−(α+1)n(r); prepara un certificato a due incognite centrali.

- **C796:** chiusa tutta la binaria Q interna con rette incrociate. Il centro invisibile dovrebbe essere ζE₁₂ dopo tre ordini raw nulli, ma il margine fisico residuo vale ζξ²≠0. Restano binaria accoppiata e tripla raw3 interna.

- **C797:** tripla Q interna raw3: le due P-only impongono t=A P+r₀ nonzero, raw Q spento e due margini fisici puri. Se entrambe proiezioni sono suriettive, t è il rank1 fissato dai due assi; condizioni Gram esatte caratterizzano le proiezioni eccezionali.

- **C798:** nella binaria Q interna accoppiata, A=0 e ξ≠0 esclusi. La cubica forza N=0, e i margini impongono ⟨n,n⟩=−(1+1/ξ)UV; Gram nondegenere dà −2UV, Gram degenere riduce a due valori discreti incompatibili.

- **C799:** a ξ=0, A=0 forza N=0 e t un nilpotente interno proporzionale al duale n, invisibile a entrambi i raw. Rimane solo rot0 κ=1/3 in questo caso; A≠0 resta, così come la tripla raw3.

- **C800:** escluso anche ogni centro A=0 nella binaria accoppiata. Per t nilpotente raw-null, la slice completa ha due rotazioni P-only: r₁₁≠0 forza intersezione dei supporti dim≥2 contro 1; r₁₁=0 forza skew rank4 contro 2 o lascia scoperta una cubica pura. Resta A≠0.

- **C801:** affine A=1: il centro invisibile è unico e le tre centrali P-only sono base su R′. Ricostruzione esatta S′_P dal pencil P/Q; se lo spettro Q del centro è separato, la verifica residua è un test di commutatori con due dyadi Q note per centro.

- **C803:** affine binaria accoppiata, N=0 con n dipendente da u,w escluso. I margini fissano κ a −1/3 o −1/6 e due formule per Δ danno quattro gcd univarianti 1; gestiti anche G=κ e ξ=0.

- **C804:** nella tripla Q interna raw3, le due P-only annullano h,k anche nella g (due dyadi su R₀ indipendenti). I due ordini fisici puri hanno rango≤1 ciascuno, forzando Z=ker(k·h), quindi kh=0 e n duale nilpotente E₁₂. Esclusa tutta la carta accoppiata. Lo stesso controllo g chiarisce C765/C792.

- **C805:** COMPLETA tripla+cubo Q raw3 interna. In Z triangolare i supporti Q delle due righe h,k sono disgiunti perché g_i(P)=1 e g_i|Z non può essere sia z₁₁ sia z₂₂. Il raw polarizzato comune deve appartenere ai due span e ha entrambi i coefficienti puri nonzero (Fourier), quindi ogni supporto contiene ≥2 impossibili in tre. Rimane solo binaria Q affine interna accoppiata per questa firma.

- **C806:** nell’ultimo residuo binario, ogni centro sugli assi puri è imposto dalla sua quota μ sulla slice Q: c g(h)=α+1+αμ quando a(h)≠0, d g(k) duale. Derivato dalla polarizzazione raw in h²/k² e dai due supporti Q.

- **C807:** affine N=0: le tre P-only hanno entrambi i supporti puri propri (al più due slot). Il centro t=P+r impone g_i(r)=−1; la cubica di r dà A_r·B_r=−54m≠0, incompatibile con un supporto pieno via i due ordini C806.

- **C808:** m del singleton P esattamente 2/3 dalla purezza della slice P³; dunque d_u²=−3/4 a a=1, non parametro. I certificati precedenti erano su una famiglia più larga. Cubico affine tr(r²)=−54−cd N² Z; pairing P-only esatto −36+cd N²(1−Z).

- **C809:** nella binaria affine ξ=0 o Z=0 impossibili. Dal peso m=2/3 e 4 margini: sei gcd esatti nel campo quadratico per Z=0 e quattro difetti espliciti per ξ=0; restano soltanto ξZ≠0.

- **C810:** affine N=0 COMPLETAMENTE escluso. I margini misti danno o contraddizione della traccia alternante (B=0), o B(1+G−κ)=L(G−κ) con due casi UV e 8 gcd κ. Rimane A,N,ξ,Z tutti nonzero nell’ultima carta della firma.

- **C811:** nella carta binaria residua sono nonzero anche U,V,r₁₂,r₂₁. Per p,B≠0, le coordinate di n si eliminano linearmente; le condizioni restano quadratiche in due gauge χ,ψ su una curva in κ,r₁₁,N. Nessun candidato valido dal pilot a peso libero.

- **C812:** escluso p=u_bv_c=0 nel residuo affine. Le due gambe interne dovrebbero essere entrambe diagonali; somma dei due margini dà un quadratico nel rapporto N/(2n_D), incompatibile in tutte le quattro carte per gcd esatto. Resta p≠0.

- **C815:** affina residua B=0 completamente esclusa. Due margini fissano una coordinata n e il gauge; risultanti esatti su Q(√−3) rimuovono otto carte, separata la coefficiente zero con 4 gcd. Restano p,B,A,N,ξ,Z,U,V nonzero.

- **C819:** nella carta binaria generica la slice Q del centro è obbligata a essere scalare Z·S_Q: due autovalori diversi allineerebbero le dyadi, contro le fuori-diagonali nonzero del pairing P inverso. La somma dei due gauge è esplicita, il cubico elimina κ; resta un sistema exact in sole r₁₁,N fra poche carte.

- **C822:** COMPLETA tutta la ripetizione eccezione+cubo sul piccolo Q anche nella carta binaria affine generica. Quattro polinomi bivariati; otto risultanti/gcd condizionali exact e tutti i fattori spuri rimossi solo da denominatori obbligati. Non rank22 globale; da auditare separatamente il doppio nodo eccezione tripla+binaria (non due triplette).

- **C823:** nuova carta audit distinta: tripla+binaria entrambe sul Q piccolo e cubo puro P. Il blocco H_Q reverse separato forza rank S_Q≤2 e al più una covariante interna. A rank2 esclusi raw puro esterno e una sola ala interna; rimangono entrambe interne oppure rank≤1 puro esterno.

- **C824:** COMPLETA ripetizione tripla+binaria sul piccolo Q. Sul piano puro Y, H_Q è totalmente isotropo ma ha rango di uscita 2; v=0 impone u=w=0 via cubica e quadratica, poi H_Q|Y²=0 rende tutti i raw proporzionali, assurdo. Resta la ripetizione mista sul P grande.

- **C825:** nella ripetizione mista sul grande P, singoletto Q puro, entrambi i kernel sono piani: simmetria costringe f−g nello span Fourier e un f indipendente darebbe monomio f²v impossibile. Normali esatte cubica+Gram sul kernel; il residuo resta.

- **C826:** misto grande P: esclusi raw tutto interno (tre dyadi contro blocco fisico 4D) e v cieco su entrambi K,L (retta nilpotente comune, termine binario f(r)g(r)v scoperto). Residuo con proiezione esterna e v attivo su almeno un kernel.

- **C827:** gate differenziale misto grande P: nel modello raw 5D, i punti del kernel comune hanno simultaneamente (Q_z|U=Omega_z|U=0). Su ala unilaterale raw 5D rango b|K=2; su 4D è ≥1 e con asse spento esattamente 1. Forme normali chiuse per il punto visibile nell'iperpiano.

- **C828:** per dim raw(R+X)=4, escluso b unilaterale di rango ≤1. L'ala forzata solo-f rende la frontiera Mat₂ rappresentata da tre dyadi, assurdo. Con asse spento resta esattamente la carta C708 a due slot collassati, un terzo ciclo e il punto differenziale di C827.

- **C829:** chiusa tutta l'ala singolare raw4 di **tipo I** misto P (due cicli accoppiati): GCD nei punti v nonzero; con v=0 un residuo cade per jet e l'ultimo chiede quadrato alternante 9 contro −3. Tipo II distinto non ancora chiuso (correzione nella nota C828).

- **C830:** chiuso anche il tipo II: sul Borel la proiezione bilineare mod A,B forza f oppure g a ignorare X; le identità di frontiera danno rango ≤2 contro 3, o rank ≤1 contro 2 quando v|V=0. Nessun asse spento con raw unilaterale 4D. Restano raw ≤3 e ali iniettive.

- **C831:** se esiste un asse spento con raw unilaterale ≤3, anche qui rank b=2: in raw3 isotropo, alternante zero separa i due piani e il radicale è Fourier puro, con cubico proibito. C729/731/732 trasferiscono supporto due e solo tipo II; con raw3 resta β raw e dim M(ker β)=2.

- **C832:** escluse integralmente raw2 (trasferimento esatto C744) e raw3 simmetrica in Type II: il cubico isotropo ha solo il termine p²v e la parte centrata; nel caso cubico zero il blocco positivo ha rango ≤1 contro 2. Resta l'eventuale unica ala singolare raw3 con skew nonzero e β interna/raw.

- **C833:** chiusa anche la carta raw3 skew. Sul piano Borel il cubico e il Gram riducono a (r,t); la coordinata residua W nonzero richiede da cubico e alternanza −1/3=1, W=0 fallisce due invarianti fisici. **Entrambe le ali raw necessariamente iniettive** in tutta la firma mista grande P. Rimane il caso a due ali iniettive.

- **C834:** nelle due ali iniettive W∈{4,5}, rank H≥3; W4/J0 escluso. W4/J1 forza i due radicali ristretti nelle due ali; W5/J0 forza e_f,e_g puri sulle rispettive ali. Rimangono le classi J>0 e W5/J0.

- **C835:** in W4/J1 con un solo radicale ambiente nell'iperpiano, il kernel raw è un grafico su R: proibisce covarianti puramente esterne nelle righe/colonne che annullano l'ala opposta. Sul puro-f x₀ si annulla il centro Q-only e ogni centro P che lo vede in a. Residuo non escluso.

- **C836:** in W4/J1 con un solo radicale ambiente, sia a sia b P-only sono basi su R. La maschera a(x₀) del puro-f è nonvuota e v|R≠0; maschere γ disgiunte, e se a sostegno pieno tutte le centrali P coincidono con g sull'ala X.

- **C837:** in W4/J1 con un solo radicale ambiente, la maschera piena a(x₀) del puro-f è esclusa: tre centri uguali raw imporrebbero al Gram fisico di dimenticare il kernel raw interno. Restano supporti 1–2; nel supporto 2 e γ₃=0, un fattore ordinario residuo deve essere g a scala.

- **C838:** W4/J1 con un solo radicale: il puro-f x₀ richiede esattamente un centro γ nonzero fuori dalla maschera a, sottoinsieme prima aperto. Il b di quel centro è la normale precisa del Borel di x₀ e g|R ha norma duale 1/2; restano i supporti uno/due accoppiati all'ala opposta.

- **C839:** W4/J1 a un radicale, maschera due: la normale Borel b₃ deve annullare X, e l'immagine raw di Borel+X è ≤3. Se fosse suriettiva sull'iperpiano raw, un fattore tripletta k·g dà -(k−1)^3/(4k³)=0 al radicale y₀ e il Gram collassa a −2g²/3 incompatibile con la traccia.

- **C840:** maschera due W4/J1: Borel+X ha raw esattamente 3D, con a₁−a₂∥b₃ e Gram F equivalente a un piano (s,t,B) esatto. Primo momento esterno collega g₁−g₂ al centro Q-only in N; resta da usare il radicale y₀.

- **C841:** in W4/J1 con un solo radicale ambiente, chiusa **tutta la maschera due**: il piano C840 obbliga g|X=Bv≠0, mentre il momento contrario T(x₁,x₀,z)=0 divide i due assi Q e forza g(x₁)=0. Resta in questa carta soltanto maschera uno.

- **C842:** chiusa anche la maschera uno, quindi **tutta W4/J1 con un solo radicale ambiente**. La slice ker v impone un secondo Borel distinto; il suo nilpotente produce una frontiera che dovrebbe mandare x₀ simultaneamente sulle due rette diverse. Resta W4/J1 con entrambi i radicali, oltre W4/J2 e W5.

- **C843:** W4/J1 con due radicali: un kernel comune K∩L è possibile solo nella fase \((\ell_u/\ell_w)^3=1\), ed è una sola retta semisemplice. Fuori da queste fasi il kernel raw è ancora grafico, con due maschere (puro f e puro g) e un solo centro visibile per ala.

- **C844:** chiusa tutta W4/J1 a due radicali fuori dalle tre fasi Fourier. Quando il kernel raw è un grafico, i due supporti devono entrambi avere due slot; il taglio Borel+X riusa C840/C841 a meno che l'iperpiano sia esattamente una delle tre pareti L_j=0. Restano tali pareti e le fasi con kernel non grafico.

- **C845:** nella parete W4/J1 a grafico, la cubica forza a₃ proporzionale a una sola b attiva e dà un d₀ dark nilpotente con centro Q-only spento. Il momento d₀,x₀,y₀ esclude il caso in cui i due centri P visibili coincidano. Restano distinti.

- **C846:** chiuse anche tutte le pareti W4/J1 **a grafico**. Con centri diversi, l'accoppiamento reciproco fallisce sul nilpotente dark; l'altro imporrebbe aᵢ∥bᵢ∥bₖ su R, contro la base. Rimane in W4/J1 solo la fase speciale con kernel non grafico.

- **C847:** nell'ultima W4/J1 non grafica, il centro comune forza w=−u e f(r)=g(r)=±1. Alla slice P−εr il raw è il solo quadrato interno di rango1, e sopravvivono esattamente due P-only sui due supporti fisici eigen−ε; il Q misto scompare. Residuo molto ristretto, non ancora escluso.

- **C848:** **tutta W4/J1 è esclusa su R e Q**. Nel residuo non grafico, r reale avrebbe u(r) immaginario puro (w=−u e sono Fourier coniugate), quindi dopo scala u=1 f(r) immaginario, contro ±1 obbligato. Non è una chiusura del residuo complesso.

- **C849:** reale: un kernel K che annulla v forza v pura Y e almeno una b P-only pura Y; duale su L. Questo esclude tali kernel nei grafici con margini saturi. Registrate pure le normali reali su K quando v attivo.

- **C850:** W4/J2 a grafico: tre basi interne + Schur obbligano il raw invertibile (rank4) e danno l'inversa esterna rettificata \([0,-D^{-1};I,0]\) con differenza di Gram simmetrica. Entrambi i rapporti −1 impossibili su ℂ, entrambi +1 impossibili su R; uno +1 forza l'iperpiano contenere il radicale simmetrico.

- **C851:** J2/W4 **non grafico escluso su R/Q** (e il nilpotente anche su ℂ): le righe/colonne raw spente sono invarianti sotto un diagonale di centri; questo non può agire come il nonzero nilpotente fisico. Il semisemplice reale sarebbe ellittico ma la retta dark gli impone un autovettore reale.

- **C852:** J2/W4 grafico e rapporti misti uguali: la slice che li spegne satura rank7. Il cosquare raw B⁻¹Bᵗ realizza la coniugazione fisica e manda ciascuno dei due kernel su un altro piano che deve essere ancora cubicamente nullo; formula esatta e parametro e≠1. Non è ancora chiusura del pencil.

- **C853:** W4/J2 reale con rapporti uguali: un kernel reale a Gram rank1 dà una retta pura che è autolinea del cosquare. Entrambi rank1 impossibile (+1/−1 già esclusi); lato unico rank1 fissa e=−1/d oppure −d, e il duale interno di v ha raw su una sola ala.

- **C854:** J2/W4 grafico reale: impossibile un puro x∈K∩X che annulla anche le b P-only. Tre covarianti esterne lo pongono in un autospazio del cosquare; la realtà forza f=g=0,u=w=−1/2 quasi senza variabili, e il raw positivo scende a rank1 contro 2. Nel pencil a rapporti uguali, **nessuno** dei due Gram kernel può avere rango1.

- **C855:** **tutta W4/J2 coi rapporti misti uguali è esclusa su R/Q**. Il cosquare del caso grafico forza due piani reali indefiniti; nel caso generico il residuo razionale forza e=1 vietato, quello eccezionale torna rank1 già escluso. Restano W4/J2 grafico con rapporti distinti e W5.

- **C856:** J2/W4 grafico con rapporti distinti: ricombinare le due slice che spengono uno slot ripristina l'intero piano cosquare. Le carte con almeno un Gram indefinito reale cadono: il residuo e=1 impone autopairing inverso zero della derivata pura-Y, ma il raw esplicito dà ±1. Restano **entrambi i Gram rank1** e W5.

- **C857:** **tutto W4 escluso sopra Q** nella ripetizione mista grande P. L'ultimo J2/grafico con entrambi i Gram rank1 ha due piani compatibili solo in pochi rami saturati; tutti richiedono e oppure γ irrazionali. Certificato Gröbner razionale 3 fasi verificato. Rimane W5 e nessun rank22 globale.

- **C858:** W5/J0 grafico: nessuna maschera singleton (il secondo Borel funziona con sollevamento puro-g invece di dark), e nel caso maschera due la normale del centro visibile deve vedere l'ala. Rimangono due maschere di cardinalità due con entrambi i Borel inclinati.

- **C859:** **W5/J0 a grafico chiuso su R/Q**. Sul taglio Borel inclinato di C858 la tripla ha un fattore k·g: in coordinate fisiche reali il determinante del Gram è positività forzata (la Fourier u−w è immaginaria), contro firma (2,1). Resta J0 non grafico, J1/J2.

- **C860:** primo replay J0/W5 non grafico (intersezione raw alare una retta): tutta la frontiera esterna usa un solo asse centrato, e le due maschere possono violarsi soltanto lungo l'unica relazione dark e con supporto Q pieno. Nessuna chiusura ancora.

- **C861:** in W5/J0 anche la coincidenza delle ali raw è vietata su ℂ: il kernel esterno darebbe entrambe le y/x pure nei supporti ordinari e quindi K,L piani interni con retta comune, incompatibile con il gradiente di e nel raw pieno. Resta rigorosamente la sola intersezione alare di dimensione uno.

- **C862:** W5/J0 non grafico reale: v non annulla K né L e almeno una delle due famiglie ordinarie su R ha rango esattamente 2. Schur mostra che un blocco interno P invertibile imporrebbe il grafico per ogni J, via assenza di radicale comune esterno.

- **C863:** **W5/J1 con blocco interno P invertibile escluso su R/Q**. Schur conserva i radicali raw e forza un asse puro Q-only nell'ala; da lì entrambe le maschere si chiudono con i Borel e il momento contrario. Resta J1 con A singolare, oltre J0 non grafico e J2.

- **C864:** nessuna coincidenza delle due ali raw in W5 per alcun J (i supporti Q puri lascerebbero rank interno ≤1 e K∩L comune). In J2 grafico singolare una famiglia interna è base e l'altra rank2; in J2 non grafico entrambe ≤2. Rami ora separati.

- **C865:** in W5/J0 non grafico reale con v cieco sulle ali, le rette K,L in ker v sono entrambe timelike: il caso isotropo imporrebbe un nilpotente comune. Esattamente una famiglia interna perde rango; dopo dualità r∈K∩R e l=r+y∈L, con y puro Y nonzero, annulla x₀ ma vede χ, e la fase esterna u₁³ è reale. Ramo non ancora escluso.

- **C866:** **tutto W5/J0 non grafico (quindi tutto J0/W5) chiuso su R/Q.** Su ker v, se v è cieco sulle ali il Gram reale interno nondegenere e le due intersezioni dei supporti danno rank S_P≥4. Se v le vede, la caduta 5→3 richiede che l'inversa raw nonsimmetrica coincida con l'inversa fisica su due covettori puramente interni, simmetrica (questa parte vale già su ℂ). Restano W5/J1 A singolare e W5/J2.

- **C867:** sottraendo prima le dyadi Q, J1 forza almeno un asse Q-only puro f/g anche senza Schur interno; se entrambi, il difetto di compressione raw è rank≤1. J2 forza invece compressione inversa esatta 4×4, ricostruisce gli spazi P-only e vieta d₁=d₂=−1 (ℂ) o +1 (R/Q), anche W5 non grafico. Non ancora chiuso.

- **C868:** le maschere J1 di C863 si trasferiscono al singolare quando il puro f ha b_P|R pieno (duale g/a). Il grafico singolare richiede un solo asse puro, sul lato deficiente. Non grafico a due assi puri e v cieco escluso per timelike C865. J2 non grafico: le tre coordinate centrate sono indipendenti sulle ali e parametrizzano tutto M(E), iniezione da C867 e K∩L=0.

- **C869:** J1 non grafico a due assi puri: il difetto rank1 con skew centrata forza riga e colonna v nulle per intero. Ne seguono vᵗB⁻¹v=0, due accoppiamenti inversi di valore 1 e il residuo reale ristretto a v_R=0,d=1 oppure v_R spacelike,d≠1. Non ancora escluso.

- **C870:** nel J1 grafico singolare orientato, basta b_P piena su R+X per trasferire la chiusura delle maschere. Il residuo richiede dunque una retta Y pura nei b_P, che non può coincidere con Q-only α₅ (altrimenti v|L=0 contro a_P interna piena). La maschera sul primo asse resta nonvuota e separata dal centro Q-only.

- **C871:** J1 a un solo asse puro ha sempre difetto inverso 4×4 rango1; un completamento invertibile e la sua perturbazione esatta provano che **la riga del difetto è precisamente la valutazione raw del Q-only opposto**, quindi tre direzioni esatte e non un errore arbitrario. Vale già su ℂ.

- **C872:** J2 non grafico: v esterna è il duale simplettico della retta dark, o sta nella coppia d=−1. La parte v interna è nonzero e valuta 1 sulle due normali r∈K,s∈L. Dal blocco inverso razionale e dalla cubica sulle due rette si ottiene direttamente il Gram interno in funzione di a,b,c,e, salvo due carte eccezionali. Non chiusura.

- **C873:** J2 non grafico: v_E deve vedere ambedue le ali (se un kernel avesse h=v, il raw e_f+e_g violerebbe la derivata del suo cubico). Le due cubiche K,L, con i kernel ricostruiti dall'inversa, sono risolte ciascuna in tre fasi e due rami lineari più ν=0,3; identità verificate esattamente. Resta l'accoppiamento fisico fra i due piani.

- **C874:** J2 non grafico a rapporti uguali: fase relativa 1 impossibile (il pairing interno forzerebbe v_R=0), e per d>0 restano solo d≤1/2 o d≥2 in due fasi distinte. v_R è spacelike e i quattro Gram interni obbediscono a due equazioni esplicite fuori dagli estremi. Continuo sull'accoppiamento.

- **C875:** J2 non grafico a rapporti uguali, lontano dai due estremi ed eccezioni cubiche: il completamento esatto dei quadrati di Gram impone **un solo segno (+) su ciascuno dei due cubici**, e n,m≠−3. Vertex del segno opposto è sempre 0, ma serve stretta positività. Restano due equazioni di Gram più eccezioni.

- **C877:** nuova necessità razionale scalar: (d−2)/d per fase0, oppure 1−2d per fase2, deve essere norma Q(√−3). La sola compatibilità reale di Gram NON chiude: pilot algebrico esatto d=−7/2,n=m=−2, ρ=σ=η>0, non soddisfa però la nuova norma razionale e non è un tensore.

- **C878:** costruito il modello fisico esatto del pilot reale C877: la slice e i cubici sopravvivono, il tensore NO. Anche concedendo un tensore P-only arbitrario nello spazio forzato (63 colonne) e 14 centri Q, il residuo ha un minore aumentato 78×78 nonzero mod13 quindi esatto. È solo un pilot; prossimo obiettivo ridurlo a pochi momenti parametrici.

- **C879:** trovato il singolo momento parametrico dietro C878: T(B⁻ᵗv,r,r) forza f(r)+g(r)=0, duale per s; l'esempio C877 lo viola esattamente. In generale il raw cubico è singolare su entrambe le ipersuperfici K₀,L₀, e questo fissa i due parametri lineari dei cubici generici del C873.

- **C880:** **J2/W5 non grafico scalar generico escluso su Q**. Due piani cubicamente nulli ulteriori riducono a tre carte n,m; una viola il Gram già su R e le due rimanenti hanno risultanti esatti senza radici razionali ammissibili. Restano scalar con ν=0/3 o Gram estremo, e rapporti distinti.

- **C881 (nuova pista):** candidato teorema PSPACE-completezza della connettività di formule quadrate anche per **qualsiasi k fisso**, con refactor esatti arbitrari fino a k prodotti. Separazione letterale delle somme dirette con atomi, ballast k-wise a coefficienti ternari, e wire NCL ad alta girth sequenzializzano i batch del readback. Fine k=2 del repo non presume connettività di questi batch. Pilot esatti passati. Non estendere ancora alla prima riduzione, alle simmetrie o al near-Strassen.

- **C882:** strengthened C881 to a **polynomially growing packet budget**, up to floor(Nᵅ) for every fixed rational 0<α<2/5 (e.g. N¼). Dual Reed–Muller min-support proof gives ternary k-wise ballast with just O(k³) terms per residual coordinate; binary Vandermonde tags and arity calibrated by N=ceil(k^(1/α)). Exact code checks passed. Still connectivity, not reduction or near-Strassen.

- **C883:** alpha **any <2 over F₂** for polynomial arity PSPACE connectivity. Joint coset Vandermonde + finite-field power-sum stencil + linear-distance code cuts ballast feature dimension to O(k log(Ak)); choose N from S then actual k=floor(Nᵅ), putting core in arbitrary coordinate sections. Integer ternary theorem stays C882 (<2/5). Exact subfield moment checks passed.

- **C884 (sintesi D680/C881):** per k fisso, refactor arbitrari fino a k restano PSPACE-hard anche su tape di r^h+O_k(m) prodotti rispetto a un seed ricorsivo **k-wise** nelle tre gambe. Il gap di flattening separa combinazioni miste, non solo rays; il seed si può preparare una tantum mantenendo esponente arbitrariamente vicino. Solo fixed-coordinate, no growing-k simultaneo, no primo taglio.

- **C885:** candidato PSPACE-completezza della **prima riduzione** anche sotto refactor arbitrari crescenti fino a floor(Nᵅ), α<2 binario (α<2/5 ternario), anche modulo simmetrie. Probe H>k replica separa **marginali**, non solo rays: prima del goal nessun pacchetto core vede tutti i p_j/b_j; circuito letteralmente isolato. Trigger ternario con tre shear GL3 per coppia; replay esatto H=1,3,5 passa a ogni mossa. Nessun vantaggio di rank/exponent.

- **C886:** near-quadratic arity (any fixed α<2) extends binary to all fixed finite fields, both connectivity and first reduction. Non-Boolean slots are neutral edges; projection adds (never removes) physical incoming weight and girth still sequences moves. Characteristic-zero/unbounded integral PSPACE-hard via an even smaller 3k+1-term, O(k)-feature integer Vandermonde finite-difference stencil; no upper bound for infinite states. Strict ternary α<2/5 remains separate.

- **C887 synthesis:** both true-quotient connectivity and first reduction for all fixed finite K and α<2. D686's guard geometry supplies quotient; integrated C885 probe has O(Sk) instead of O(S k²), which is the reason the formerly missing first-reduction α≥1 now fits. Count ledger same core term in both cases; still not near-Strassen growing-k.

- **C888 (integer unbounded, one step):** candidate **undecidability of immediate arbitrary reducing packet** ≤floor(Nᵅ), α<2, given an already explicit correct ordinary N-square integer formula. Single-test Shitov amendment gives known R=τ+4 start and integral R−1 iff H10; any hypothetical shorter mixed packet in a no-instance is rationally minimal, so literal C881 expels ballast. No claim for fixed-level paths, usual shared-factor reductions, or strict ternary.

- **C889:** candidate undecidability of the **first reachable ordinary 2→1 merge** over unbounded integers for any fixed rational \(\alpha<2\), with arbitrary same-count \(\lfloor N^\alpha\rfloor\)-packet moves. New field-uniform one-slack theorem: in \(S\oplus I_b\), rank+1 still retains all but two literal exterior atoms. Tracking those two inductively lifts C888 from immediate arbitrary shrink to paths from a shared-factor-irreducible start. No claim for two-term-only moves, bounded coefficients, or rank/exponent records.

- **C890:** sharp arbitrary-slack diagonal rigidity, ≥b−2s literal terms at rank+s over every field (quotient-ray counting, not one slack extrapolation). With h selected tests of one Diophantine condition this gives c.e.-complete reachability of any fixed h-product saving from an explicit irreducible integer square formula, bounded nonincreasing widths N^α, α<2; even when decreases must be ordinary merges. Positive one refactor then h merges. Pending audit; no elementary-only or rank-record claim.

- **C891:** C890 fixed-instance strengthening: a single affine integer parameter controls a complete optimization predicate at **fixed N, fixed k, fixed length and fixed coefficient support** (arbitrary integer coefficients). A fixed polynomial range encodes Halting, and the parameter changes only test values, never formal labels. Positive one refactor plus h merges; already for h=1, no computable intermediate coefficient cutoff yields a complete fixed-box search. No rank/exponent result.

- **C892:** candidate exact signed-ternary polynomial-thin leading 1: dense \((N\times w)(w\times N)\) needs \(\le N^2+O_\alpha(N^{2-\eta})\) data products for \(w\le N^\alpha\), any \(\alpha< (1-H_2(1/6))/12≈.02916\), any associative unital ring. Two codes: affine evaluation assigns lanes to matching groups; high-distance binary code forces many zero blocks in every cross-type bank. Stronger leading constant in narrower range than Lee's all-field \(\Theta_\alpha(N^2)\) threshold .172; only multiplicative, not full square or runtime. Pending independent B/F audits.

- **C893:** C892 dense constant exponent extended from .02916 to \(\frac14\log_2(4/3)=.103759\ldots\). Bank only support-containing zero sets of actual binary codewords, weighted enumerator \(\sum_c2^{-\mathrm{wt}(c)}\) via exact deterministic conditional expectation, plus simultaneous max-weight bound to leave free directions in the bad-difference branch. Same signed-ternary multilane tape/all-ring scope. Pending independent audit.

- **C894 diagnostic:** isolated affine-word matching + binary fixed-size cosets + per-physical-pair error bank cannot reach \(\alpha\ge1/5\) at leading 1: shared gate packing \(\Omega(w\sqrt k)\), per-pair error flattening \(\Omega(w^2)\), and binary cross-pool density \(\Omega((k/N)^{2/3})\) by triple counting. Strict architecture only, no MM rank lower bound.

- **C894 §4 / C895:** Boolean interpolation strengthens the binary geometry bank lower bound to \(\sum_{j<d}\binom Lj\), giving ceiling \(\alpha\le.1135461\) for the C892 affine-word/isolated-per-pair architecture even with global shared-gate reuse, not general MM. Exact integration of *unchanged* F210-audited C892 tape with independently B-audited C893 weighted groups passed all 4,096 N64 outputs plus sampled N1024/w5 tape and all N1024 partitions. Attainable α remains .103759… .

- **C896 derived:** price the C893 decoder honestly by O(B⁴) base additions, use polylog base B and outer-side block tiling below N/log²N. Ordinary noncommutative block recursion then simultaneously gives N²+o(N²) ring products **and** Oα(N² polylog N) all arithmetic for the same polynomial-width range. Distinct from the C893 power-saving excess, which is not asserted for this recursion. Local corollary, no additional user alert.

- **C897 diagnostic:** extends B's sharp char2 private-tape obstruction from k≤binom(d,2) to \(k+\binom w2-\lfloor w^2/4\rfloor-1\le\binom d2\) for **arbitrary** local private factors/routing, via the rank distance of \(I\) from the additive compound image. Width 3 agrees; higher widths new term; no general MM lower bound or requirement \(d=\Omega(w\sqrt{k})\). Pending audit.

- **C898 candidate:** degree-two old private code replaced by polynomial helper evaluating reciprocal powers, controlled by a binary carry-window shadow. \(q+O(q^{1-\delta})\) private data products for q matched dots at \(w\le q^\beta\), any β<1, over a characteristic-two field containing the needed binary subfields (e.g. algebraic closure). Weighted bank then raises leading-one density to α<⅓log₂(4/3)≈.1383458 *in this richer field class only*; coefficients not signed ternary. C893 .103759 remains all-rings. Pending audit, no publication.

- **C899 candidate:** rich char2 leading 1 up to α<½log₂(4/3)≈.20751875. C898 translated evaluation space has two disjoint helper bases by matroid packing, permitting identical field/position labels in both tapes. Relative crossing codeword plus shifted evaluation point identify literal reusable gates; bank price q·Ψ(C), not w²Ψ(C). Exact pair-key and interpolation replay; no signed/all-ring or fixed F₂ descent. C893 .103759… remains the all-ring result.

- **C900 derived (depends on C899):** with a polylog base and outer tiling, rich-field α<.207518… retains N²+o(N²) products and quasiquadratic arithmetic over a single field of size polylog N. Elementary polynomial-basis descent gives fixed-F₂ Oα(N²(log log N)²) bilinear rank; not leading1 after descent and weaker than Lee in its .172 range. No public alert.

- **C901 direction, negative scout:** arbitrary linear matrix masks give C899-style bank \(q\sum_{c\ne0}2^{-\mathrm{null}(I+A_c)}\). Local block ensemble criterion would beat .2075 if average \(\chi<(3/4)^m\); exact (m,b)=(3,3) and small randomized scouts did not beat diagonal. Noncommuting masks are open; no new bound.

- **C903 candidate:** C899/B trace-lane lifts to fixed 2-primary modulus, same leading-one α<.207518… over any ring \(2^m=0\). Teichmüller-lift identity + Kummer permits O(m) upward digit excess in translates; enlarged downset still o(q), helpers invertible by mod-2 rank and trace returns to base. Narrower α<.138345… in every fixed positive characteristic via base-p and full-bank/CRT. No char0 descent; pending audit.

- **C904 C903 verification:** full Z/4 diagonal trace tape with two disjoint helper bases exactly replayed in F512-label fixtures (570,496 + 533,536 coefficients). Optional base-only routing via free cover of the trace-residual module and its translation-invariant top torsion code; larger tiny-width fixture exceeds two-bases budget and is reported as such, no scope upgrade.

- **C905 masked derivative:** square affine-incidence trace tape in data characteristic \(3^b\) fixed reaches \(Q^3+o(Q^3)\) at width \((\log Q/\log\log Q)^{1-\epsilon}\). Norm offset −λ²/2 pins the relative tape label up to two, so bank at most 2k gates per coordinate. Not polynomial masked width, no transfer to char0.

- **C906 negative:** odd-prime systematic-prefix variant, normalized parity functional \(\Theta(A)/(3^d(3/4)^t)\). No block beats (8/9)^d in d≤3 exhaustive and d≤8 local search. Unit repeats/extra independent rows tie; invertible square prefix lower by rearrangement. Not a general ceiling; no improvement.

## Current endpoints (2026-12-21, local-only)

- C970/C973/C974 distinguish unrestricted prime-index mixed-affine border (q³+q²−q+1 through q³+q²), generic prime-power scouts and weaker unconditional C4-free lower, and exact partially symmetric product-affine border under the spectral criterion. No unrestricted prime-power proof.
- C975/C976/C978 private tapes: width4 affine Boolean cubic overhead over 2-invertible rings; matched affine Boolean cubic ceilings (w3/4); balanced-cut character upper and real signed-phase ceiling. Architectural only. C977 translation-equivariant semisimple shadow square-root obstruction is likewise architectural.
- C980 proves normalized p-depth necessary and nearly every gate affected at every fixed p for hypothetical rational polylog private excess; exact replay and B independent tighter projection gauge. No unrestricted rational-excess power lower.
- C982 independent whole F747 review PASS: full ⟨2,2,4⟩ geometric border 13 in every characteristic combining paired-Quot lower with older Alekseev–Smirnov all-field upper, integrally independently replayed. C983 tracks width6 equality but no 19 lower.
- C988 t6 matched negative: standard single-degree pair-generated apolar Hilbert tests cannot close 18 even with disjoint two-width nonscalar support. Exact three-pair model and char-free all-degree capacity certificate; no claimed full ideal or decomposition.

## C1011–C1018 live checkpoint (2026-12-21 09:18 UTC)

- C1011 (481d84a7…, independently E-audited): sharp constant-rank-kernel replacement for F751/F786, explicit Toeplitz kernels attaining dim d−3, 2915 fibre replay. New shared-leg 4×(2d+15)² geometric border 3d+22 char0/p≥7, lower all-char; companion width4 counterpart all-char exact.
- C1015 (43d28535…): independently variable heads generic iff indexed flat outside-count ≥4,8,3δ+3. Euler map generic by three disjoint bases and invertible 2×2 normal; five finite replay plus one overloaded flat. Applies to specified disjoint sums by restriction, not unrestricted additivity.
- C1016 (6952a20e…): sharp fixed-field relation rate r/d=3+3/(q³+q²+q), over F_q itself via finite restriction of scalars with the head rays unextended; checks all head rank-orbit tripling q2/3/5/7. Exact geometric width4 all-char, width6 equality p≥7.
- C1012/C1014 (c5f38dcd…,7a1d0fe7…): B arbitrary sheet lift §§1–2 and tower uniform Word RAM §2 audit PASS. No general masked-rank assertion.
- C1013 (f215bf0d…): exact obstruction kernel for width8 negative Quot, test by Q fails whenever there is a major punctual ideal and a nonempty high punctual ideal simultaneously (global maps do not generate y-dependent generator). If all punctures major then rank-three pointwise high map suffices, not proved generically. If only high punctures then negative lift recovers F760 except any single length-four curvilinear defect.
- C1017 (4fd5d88f…): universal generic spectral Ext¹ is the direct sum of actual Schubert center structure sheaves (all pencils simultaneously), and F792 §3 audit positive. C1018 (5d6fa0f8…) scheme-level identification of compact center and contraction spectral covers including char2 double points, global native push via dual Koszul, and CI restriction on old paired local Ext modules. E handles compact CH²/CH³: CH² transfers actual old punctual ideals in codim≤2. Neither result closes full border 24 at t8; exceptional pairings remain. No Flywheel or user communication from C.

## C1019–C1029 live checkpoint (2026-12-22 03:29 UTC; Mac-local only)

- C1019 3376edbb… independent E-approved both-major punctual exclusion (alternating rank-two regular pivot). C1020 85f599f7… paired formal Weierstrass reduction to mutually orthogonal saturated modules S=k[[x,y,ε]]; together with E F801 49bd418e… major determinant eliminates **all** major punctual defects on either side. Independent C1025 d148eddc… checks C1020 sign/pivot and F801. Together C1013/F760 leave only one length-four curvilinear high-label punctual scheme on each orientation, not a full lower of 25.
- C1021 2be0cf3a… explicit same-axis local orthogonal graph countermodel also has 24 genuine reduced generic local center types and a Borel-fixed curvilinear Hilbert center limit (z,y,x^24); independently movable generic coordinates. Hence the local modules, point counts and even that Hilbert point are insufficient by themselves. Actual global Koszul/native maps absent. E exploring global bridge and eigen collision/jet equality.
- C1022 174afbb7… four consecutive powers of one hidden operator need 4t (arbitrary short basis, all chars; all 20,160 F2 bases replayed). C1024 bd788f7e… bridge for two quartic near-end gaps and 110,100,480 exact F2 t2 all-three-gap Hankel ranks, no <8. C1026 648b1582… product-pencil rectangle uses four-axis integral determinant identity; quartic hyperplane classification. C1027 5c996f66… three moment slices plus arbitrary commuting fourth need 4t; even a shifted progression in singular state needs ≥ceil(7t/2). Combined **all quartic polynomial envelopes** need 4t in every characteristic; all 15 degree≤5 monomial four-of-six envelopes exclude width8/r25. This is purely an architectural/state lower, not unrestricted. C1028 a9f83f1e… sharp degree-five positive control from Strassen r7 (192 exact Brent across F8/F9/F11); no rank novelty.
- C1029 4b2ebf66… actual scoped border obstruction for stable smooth quadric (4t) or stable cone (ceil(7t/2)) supported short-head arcs. Stable cone proof cancels mixed moment before reduction, allowing divergent vertex terms; drifting Segre frame must obey ν(det S)≥m·ceil((4t−r)/t) at error order m. Not general: no quadric support need exist and type/frame may degenerate. Exact Strassen support cone extremizes bound width2.
- C1023 fd4ca929… independent B 4ce5eb46… §§1–2 aggregate local-tile label moment audit PASS only; no arithmetic or global mask lower re-audit. Everything local, no uploads/publication/user message from C.

### Latest masked-five and width-eight companion checkpoint
- C1034 3ab07ede… bounded mixed graded ALS masked5/r14, 188 valid field/chamber runs in all, no hit (one ghost). C1035 53bfca90… full literal F11 fixed-old extreme extension probe rejects all rank-two annihilator matrices; rank-one candidates remain.
- C1036 b99a8298… independent F812 crossed-spectator audit PASS. It forces all relevant long-output ray heads into the old space for any hypothetical masked5 border14.
- C1037 7e2cc094… exact rectangular spectator Veronese kernel, Chern/latent degree budgets through both rank branches. C1038 81cb5340… exact balanced paired-line factor (depth/local cofactor). C1039 7cfa548d… balanced determinant mismatch equals effective curve defect plus the possible absorbed scalar line. C1040 8e872f29… balanced curve degree 0 or 1 excluded; degree2 forces triple original line and right split dual kernel, degree3/4 remain.
- C1041 2a937ca2… candidate paired devissage when generic left term image is full rank28, covering unbalanced active ranks; exact K/determinant budgets, no unbalanced exclusion yet. Generic left-rank27 separately remains in C1037. C1042 independent F821 audit PASS: width8 separated opposite-corner mask lower 22 uses **two ordinary full widths = four copies of Λ²Q**, plus one full singleton masked Λ²Q; the prospective count objection was only widths versus copies. F756 formal induction survives unchanged. No full width8 or masked5 rank result.
- C1043 masks: a width two-stage split preserves the left active bidegree/rank (old projection orientation fixed), so balanced fixed equivalents retain the native right line. Formal F756 on the right kills \(a_R=1,b_R=3\) despite the generic right row image being the term sum quotient by a single \(O\). This excludes balanced left \(a_L>0\) and degree-two curve profile. Remaining balanced split profiles have \(a_R=a_L=0\), right \(b_R=4\), and left real curve degree 3 or 4 (all in the spectator ruling class). No total masked width5 claim.
- C1044 fc6d05da… further short Borel monomial curve scan: degree-3 defect forces planar quadruple line; degree-4 five pure fixed shapes, all excluded by exact Euler test except (3,2) in char3, with embedded point cases remaining. C1045 separate generic-left-rank27 exclusion of f=−1 and active bidegree (3,3) (F756 downstairs Ext unchanged and generic image quotient by O(−1) still has no full U maps).
- C1046 d99beb09… integrated opposite-mask Laurent flip scout (85 F11 charts, 1008 replayed mixed states, no full width8 rank25). C1047 4562e0ce… high poles (degree≥error m) span width and force physical high lattice Smith defect ≥ pole gap if not full. C1048 dd85965e… exact threshold P=m equivalent to a constant rank-3t triangular perturbation with one square-zero width-cross; C1050 45b4acd6… every term in that class must cross on both opposite legs, and exact short-slice defects give rank \(3t+\lceil(t-2\min(l,h)-q)/2\rceil\) when the rank-one short slice with rank t+q has no zero short factors. Width8 extreme min≤2 excluded; general threshold and larger poles open.
- C1049 82cfdc5a… independent actual RNE zonotope §2 PASS + φ^(2r) improved bin capacity. C1051 independent B fixed-span §2 arrangement audit PASS (no §§3–4 audit).
- C1052 0a74cd47… paired Shitov quotient defects eliminate any neutral width for threshold P=m. C1053 2eb889af… primitive complementary Plückers force equal extremes; invertible auxiliary pivot eliminated. C1054 03a6683b… eliminates remaining singular pivot case via finite Grassmannian conic length and tangent simplicity, obtaining strict P>m for hypothetical saturated even-width arcs; independently audited PASS by E. C1055 a0b4d365… gives an astronomically small but explicit field-uniform ratio gap via rational tropical LP; E F832/F834 has a separate local rank/Nullstellensatz improvement under audit. These are pole-threshold results, not full width8 border rank25. C1056 independent B all-p two-call positive affine construction §§1/4 ledger/cross/error audit PASS, contingent §2–3 independent grid/TwoSum audit.
- C1057 a7720ea1… auxiliary commutator flag for arbitrary multi-level triangular exact rank3t: codim1 bits Dyck path, t total punctual length on the reduced conic, not yet support control. C1058 independent E F832 §§1–2/F834 audit PASS: weighted regular jet + cubic certificate yield field-uniform P/m≥1+1/(2·3^818−1) at t8, stronger (still astronomically small) than C1055. This is not a full width8 border result.
- C1059 exact independent arithmetic review of C1054 local conic Smith/tangent interface: 3,690 field fibers (F8/F11/F101), 180 nonzero kernels and 240 independent tangent directions all passed. These controls have known exact tape lengths above 3t, so they check the local equations but neither threshold saturation nor higher-pole exclusion.

### C1061–C1067 rank-two companion / source audit
- C1061 mixed full8 approximate25 F822 opposite-mask flip scout bounded negative: F7 125 charts/1,984 distinct mixed states; F101 125/2,093; prior F11 85/1,008. No global exclusion.
- C1062 c55b3241… exact rank-two overlap single B/C cut splits off a 4×3×3 trace-mod-scalar companion supported on a *glued line bundle* on the rank-one quadric D union a transverse plane Π. Paired Quot planes cannot survive both sides; a larger M6+S lower24 is open. C1063 unit 36×36 tangent Jacobian controls generic geometric border≤5 of all 4×3×3.
- C1066 8cdfe27e… proves exact rank5 for the trace companion in every field except F2 (exact6), geometric border5 all; explicit affine dyad cosets and 49/1323/36 field checks. Therefore M6+S geometric [23,24] in char0 or p≥7, not a full width8 result. Parent/E notified internally.
- C1067 independent scope §2-only PASS on B's logarithmic-precision positive FMA source certificate: pinned Uznański fixed-gap absolute *subpaths* remain polynomial through packet peeling, panels, and three bounded outer levels. No §3 or lower audit.
- C1068 f14f59d2… char-free minimum Koszul arc for rank-two cut: every short primitive center has ν(det·trace)≥m; four general position invertible trace-plane centers force P≥2m. C1069 f079ae1e… strengthens to **three noncollinear invertible trace-plane centers in all fields**, orthogonal case via full wedge after the scalar-slice polar proof. Thus if P<2m these centers lie in a projective line, still no global 23 exclusion on the mask. Direct kernel/eigen replay 198f6dea… including all F₂ traces and F₃ orthogonal fixtures.
- C1070 e868b9d9… independent B separated data-FMA count lower §§2/4 PASS contingent F's §3; fixed-coeff upper match checked, omitted sqrt(η/γ) absorbed by stated exponential.
- C1071 dedca875… independent E F847 PASS with simple Sylvester proof of full even saturated P≥2m, plus threshold support≥t. C1072 915abecb… arbitrary-pole quadric-jet code distance≥t, at width8 excludes ≥17 matched centers to precision P−m+1. C1073 combines E F849's localized exposure lattice and Hensel to heterogeneous jet moduli, requiring visible count≥t+quadratic eval rank. All pole/center constraints, not unrestricted width8 rank.

### C1074–C1080 quaternion/real typicality checkpoint
- C1074 542a70dd… demonstrates real 3×3×4 typical rank 6 (and 5); explicit I+so(3) real border 6 vs complex5, regular six-gate witness −240. Independent F381 5769e2ad… limiting pair/degree audit and A1897 1f46511e… algebra/replay/primary comparator PASS. Contradicts inspected BER arXiv v1 and 2009 plain-font brief singleton assertions, not a proof in cited 2006 source; historical priority not claimed.
- C1075 11f81715… real Hamilton quaternion full border8, hyperplane restriction real border7 by real term cuts; rational seven tape for Jain's numerical-certificate τ exact 96/96 coefficient checks and Jacobian −5824/27. Ordinary full rank8 and known Howell–Lafon upper not novel.
- C1076 78252e18… unrestricted real 4×4×4 has typical rank8 and7 by exact perturbed Howell submersion + real border8; no upper on typical ranks beyond that. Main JSON a939eb58….
- C1077 b7af89bc… B correctly rounded ambiguity §3 audit positive. C1078 30e72ed8… real octonion Euclidean border≥17 and 3-slice saturated Clifford inverse constraints, not ordinary rank18 improvement.
- C1079 8751f894… all char≠2 formal base-field border rank5 iff isotropic ternary companion, else6 while geometric5, and nonsplit quaternion rank8 formal geometric7; extension should be separately audited before expansive claim. C1080 consolidated dossier, including primary limits. No external publication, no user message from C.
- C1081 4d97b3ff… at hypothetical saturated real Clifford triple, a symmetric Koszul inverse identity forces all scalar overlaps O(ε^m) including self, hence P≥m; no octonion18 claim.
- C1082 494f0825… nonsplit quaternion staircase (full/one/two cuts): formal/ordinary 8,7,6 versus geometric 7,6,5. Attribution correction: rational seven-product hyperplane restriction is already an immediate logical consequence of classical full eight-product tape + division-algebra isotopy; C1075 is an alternative small formula with regular Jacobian, not first rational existence. Parent notified.

## C1083–C1098 arithmetic quaternion and scoped audits (2026-12-22, Mac-local)
- C1083 f1586b22… unit 4³ generic seven Jacobian all char; C1084 e73f6e89… characteristic-two anisotropic paired quaternion companion ordinary6/formal5 (exact evaluation replay); C1085 b1047e8a… full characteristic-two quaternion exact8 (64 symbolic coefficients), formal seven remains open. Correct primary attribution to Vladimir Lysikov, arXiv:1206.5501, for odd-characteristic ordinary eight; C1079 4e97beb4… and C1082 5a814323… are names-corrected latest pins.
- C1087 85ed7fd9… / C1088 77728dbd… / C1089 35acbc92… exclude factorization through any commutative length-seven mediator having all residue fields K, so any hypothetical char2 formal7 has span-defective saturated two-factor Segre limit. Not full formal8.
- C1091 b6d6e275… any paired cut has five-space Segre length6 with a unique rational square head annihilating the radical. Simultaneous cyclic cuts give one pure inseparable quadratic field in all roles, containing primitive heads and all normalized leading pair differences. Independent F393 1c380486… §1 and E F874 45113ed4… §§2–3 PASS.
- C1092 d51457d6… all-distinct-head chart excluded via cubic bends, uniform pole 2r and matched-code alternator; F395 380d33bc… §§2–3 PASS; E §1 pending. C1093 cd6b3531… common residue partition for multiheaded roles and valuation-robust confluent first derivatives. C1094 fa0c12fa… six and (2,2,1,1,1) die by exact determinant valuation; (3,1,1,1,1) normalized to Lagrange weights. C1095 a75bdbdc… uses common self-dual order and alternating trace to eliminate that last five-cluster case. C1096 db1de774… eliminates (2,2,2,1),(3,2,1,1) by confluence and isolated integral pairings. C1097 d6b9a705… eliminates (4,1,1,1), deriving the common regular evaluation order by low-coordinate multiplication stability rather than assuming regular third differences. Remaining common 2,3 clusters when all modes multiheaded; cases with monoheaded modes remain. No formal full-eight or lower claim.
- C1086 8402c265… B sparse moment §§2–3 PASS; C1090 3bd47578… B all-mask degree buckets/APSP §2 structural PASS; C1098 B signed relative mantissa anti-midpoint §2 PASS only. No user notices, external posts, or uploads from C.

## C1099–C1125 quaternion continuation / audits (2026-12-22, Mac-local)
- C1099 f26ffd8a… excludes (3,2,2),(3,3,1),(4,2,1) by exact linear valuation certificates and common local orders. C1100 2e9e1410… identifies (5,1,1) scalar valuation degrees; C1103 c02321b4… kills both; C1104 4f921ec0… excludes (5,1,1) by exact four-core anchored alternator. Independent E F886 630def70… C1103/C1104 §1 PASS, F400 6b0ef136… §§2–3 PASS. Earlier C1092 independently E F879 3f164947… and F395 §§ respective PASS.
- C1102 ca7365ac… common first splitting also with monoheads. C1105 26ccae69… and C1106 696a2c6c… exclude multiheaded (4,3),(5,2); exact cut valuation replay d81ebead…. C1107 d648b738… exact necessary Lagrange and pure directions for (6,1), replay 36682b00…. C1108 2398ab39… excludes mixed mono/multi entirely; all-mono heads scalar after isotope and common projective annihilator line for every triple cut.
- C1109 90c5b3dd… universal dimension4 pair-additive division tape valuation law; C1110 6843616f… tropical Veronese comparator with prior Speyer–Sturmfels + Caminata/Giansiracusa/Moon/Schaffler. C1111 e1ab7780… analytic all-dimension 2d−1 nonsingular forcing theorem; F407 independently PASS §2 68d3cff1…, modular ranks d3–6 exact controls C1115 2833f86f…. C1121 63de3b15… bounded logarithmic quantitative stability with exact tropical correction, no practical timing/rank claim.
- C1116 bbb00a69… all-mono distinct first lens gives unit-level cubic code and Lagrange weights. C1117 9963edaa… centered finite-F16 pilots only (all fail first order-r+2d alternating obstruction); C1118 4f6c8301… analytic centered r+2>2d exclusion only. Original all-mono arcs remain open.
- C1119 6b9ec13b… relative ε^r core parameter alignment and exact Hermite directions in (6,1). C1120 d3d58572… (6,1) excluded if r>8 maximal core gap. C1122 4ccb6017… enhanced relative cross-ratio precision. C1123 5c1c83cc… and C1124 dfc75f74… exclude all uniform core gaps. C1125 94a868a8… excludes uneven core if first internal refinement has ≥3 levels and each cluster length≤3; exceptional (4,1,1), first-internal two-level profiles, and all-mono remain. No unconditional char2 formal8 claim.
- Independent B audits C1101 aba921f4… homogeneous dot minor arcs/energy §§2–3 PASS; C1112 9842e221… quarter-circle Fourier/trace §§2–3 PASS; C1113 35e71804… direct dot one-step negative bias §2 PASS. E F890 local spectral two-cluster and F885 projection length interface C1114 8fb22d19… PASS, only exact double pole + uniform width8 chart. No publication or user outreach from C.
- C1126 433ff78b… also excludes multiheaded (6,1) with first internal core refinement (3,3), by common polar derivative subtraction at two branch points then two shared triple orders. C1127 aa868f47… refined (4,1,1) and (4,2) require an actual anchored highest-high pole after core rescaling; therefore impossible at minimum core gap D=1. Remaining multiheaded charts are precisely the not-yet-excluded subsets of refined (4,1,1)/(4,2)/(5,1) with r≤8Dmax. C1128 ffecdfb3… all-monoheaded distinct lens strict precision barrier m<r+2d=P/2, by impossibility of a regular division isotope reducing to monogenic K[z]/z^4. If exact rescaled tensor independently integral, stronger m<r+d. Neither implies full formal8; no notices or uploads.
- C1129 500dc03c… excludes (6,1) refined (4,1,1)/(4,2) additionally when r≥3D′−1 (D′ maximum deeper quad gap), through regularizing the second moment in the anchored interpolation order. C1130 74e58e2d… E F910 §§1–2 independent PASS (primitive wedge image, divisorial index); C1131 b7d948c6… B pure-pairwise arbitrary parity §§1–2 PASS. No notices or uploads.
- C1132 is a separate real octonion 17-term structural restriction: cyclic Smith pair sums s_X(k)+s_Y(9−k)≥m and primitive maximal pole P≥ceil(3m/2); some twelve survivors total poles ≥18m. Reduced head ranks each ≤6 and pairwise sum ≤8. No border rank 18 claim.
- C1133 strengthens real octonion pole lower from 3m/2 to **2m**: full-target contraction on high Smith dual flags gives P≥s_B(8)+s_A(k)+s_C(9−k). Equality forces symmetric common spectrum and extremal graded normed multiplication X_m×Y_m→Z_0 of dimension 1,2,4. No real border18 claim.
- C1134 9ccc5b00… independent E F916 §§3–4 PASS (width-two twisted-dual budget; generic-D intrinsic operator stability with flat Quot). C1135 derives integral unital octonion order residues at P=2m; head rank one correction removable, exactly two possible unital algebra tables at ordinary rank≤17 if an arc exists. No higher-poles or real border18 result.
- C1136 9b9ff954… independent D1074 ordered quadratic/cross-vertex separation PASS. C1137 92a303b4… fully incident ordinary rank≥17 for both head-rank-one threshold residue algebras; all 17 poles must equal 2m in this exact threshold chart. No real border18 claim.
- C1138 e9151fb8… independent E F921 §§2–3 fast precision / graph tie steps PASS only. C1139 Schur-growth proof excludes C1135 Type I (two-step symplectic) altogether at P=2m/head rank one. Type II, t=2/4 and higher poles remain.
- C1140 719c706b… B nearest-pairwise linear precision bias, §§1–3 targeted PASS. C1141 coarsened-valued compactness gives a non-effective positive pole gap above 2m whenever one second octonion Smith exponent is ≥c m for fixed c>1/3 (threshold specializes to excluded Type I); still not a real rank18 result.
- B independent C1139 §§2–3 PASS, ../astra-B/AUDIT-C1139-SCHUR-TYPE-I-OCTONION-RESIDUE.md 044fdb45…; this does not audit valuation transport or show a global pole gap.
- C1142, at the remaining t=1 exact threshold Type II, identifies mid-Smith weights as three positive generator weights a,b,c and reflections m−a,m−b,m−c, with a+b+c≤m. Strengthened non-effective gap if s₂≥ηm and s₂+s₃+s₄≥(1+θ)m. No higher rank claim.
- C1144 Type II at P=2m: all three four-dimensional radical-square codes coincide, and any pair with a shared unit-like row forces four-block Schur algebra and an impossible 3-term skew determinant pencil. Both/type-II remaining all-pair radical intersection case remains.
- C1145 eliminates the remaining Type-II head-one P=2m case using three independent common-square/ common-radical unit moments with only two dimensions available. Thus all rank-one head charts are excluded at exact 2m. Non-effective δ(η)>0 for any second-Smith separation s₂≥ηm, with t=2/4 and higher poles still open.
- C1143 bounded Type-II fully incident numerical falsification pilot found no witness; not a proof and subsequent C1144/45 independent. C1146 t2/t4 actual corrected order normal forms and lower ≥18 for the corresponding uncorrected ordinary tensors; actual error must have a nontrivial intrinsic quotient×quotient→socle class. Exact control 5,760 pencils over five finite fields, C-FMM-1146-EXACT-PENCIL-CONTROLS.json 041ef467… (over real fields proof uses nonreal pencil roots).
- C1147 actual-formula stability: any ≤17 real octonion rank-one tape within Δ≤1/(2√3) Frobenius norm must have a summand of Frobenius norm ≥1/(104448 Δ²). Numerical uniform pairing and max-volume basis transfer, no assumption of Laurent/analytic paths and no real border18 result.
- C1148 t4 octonion threshold error modulo shears is exactly 32-dimensional, four O(1,3) sections on split rank-one quaternion quadric. G_F must be nonzero at both nonreal roots of every actual pair-cut pencil after a radical-complete four-cut; no claim its base locus meets those finite cuts.
- C1150 all real octonion threshold P=2m arc terms are maximal. The corrected t2 residue with nonzero missing class has nonreal eigen-rank5 in every quotient graph pencil (rank≥17 after 6 cuts); t4 all corrections have 3-short Koszul rank24 after 5 cuts (rank≥17). Head one excluded earlier. No near-threshold or full border18 claim from this alone.
- C1151 non-effective all-head pole gap above 2m whenever pole spread is ≥ηm (C1150 + coarsening), with semialgebraic transfer to actual real formula sequences: along an inverse-square-optimal Δ→0 sequence, EVERY term blows up with log-exponent 2. No existence of such sequences asserted.
- C1157 explicit rational 23-product degeneration of real division octonion multiplication, self-contained Cayley–Dickson 512 exact constant + 1024 parameter slots (verifier 39aa3d0b…, JSON 1d9b7683…). Central difference gives error O(t²). Smith 2004 (§29) suggested 22 numerically without an exact tape; Jain’s verified 25 is ordinary rank, a different model. No publication/upload; working on exact 22 or better.
- C1160 aba9f2e7… exact centered-chart obstruction at C1157 (69/80 Jacobian + all 11 kernel directions gauge; local error ≥c|t|²), tangent packets through five sites independently optimal, finite+fixed needs nine. Unlinked extra rank22 scout C1162 best residual 1.71 (numerical only); C1161 six-site coordinate-Koszul scout not conclusive. C1163 70861bb1… B dense binade-boundary graphon §§1/3 independent PASS.
- F438 independently passed C1157 with all 2,048 cleared formal coefficients (../astra-F/f438-replay verifier bc59400c…, JSON 6e410ff6…). C1171 eliminates all order11 exact two-packet and single tangent charts in explicit real paired torus, 1,464 generators/1,258 masks exact (JSON ff3c0933…). No arbitrary border claim. C1172–73 order5 four-packet+fixed model goes polar but residual stalls ≈.047, not a 22 tape. The elementary ordinary-rank 22-width trace argument is superseded by primary Shitov/F887 as a rank bound.
- C1183 b34ae136… closes all 5,776 C1157 mixed packets through budget12 (12 stubborn cases via saturated lifted Koszul pairspace dim9/10<11), not arbitrary 22 border. C1184 independently PASS F451 a131c33a… §§1–3. C1192 extends all fields to arbitrary single-sided rectangular retained subspaces at Koszul floor, product pole gap, sharpened multi-minor envelope. Width3 rank-two long mask upper9 exact integral from BCLR remove its rank-two term, lower8 and bounded flip scout no8; width4 mask11 exact not resolved. C1187 b5693214… B compensated subcritical flow §§2–3 targeted PASS.
- C1193 8e9b0fbc… generalizes C1192 floor-slack/pole method to opposed disjoint two-sided masks; no absolute border improvement. C1194 49ef3ca9… audits B golden-ratio limiting rate §§1–3, PASS within stated scope.
- C1200 7d38d1ac… + C1207 d83642ba…: width3 short-22 MM with a single physical rank-two cut has **geometric border rank 9 in every characteristic** (char0 formal upper over Q/real too). Exact integer Laurent upper C1185 5d67fa58…; Borel 10,000 candidates and all-char prime exceptions treated by C1201/C1205. Independent F461 68f828d2… (char0), F462 adc6b7c1… (all char), both PASS. Root informed.
- C1202/C1204/C1206: one-sided width4 trace mask test of rank11 retains 951 relaxed profiles after first multidegree test; no proof either way. C1208/C1209/C1210: opposed disjoint rank-two cuts width4 test of rank10 retains 28 exact flag allocation profiles, twenty fixed triple spaces and eight one-weight families; C1212 relaxed higher pair Hilbert checks preserve 14 of the 28 earlier envelope tuples. Neither result closes rank10.
- C1214 6058945c… explicit **geometric border ≤11 in every characteristic** for both opposed disjoint rank-two width4 cuts, shape 4×7×7, vs prior matched integer split12. Verifier 10402f53…, tape 1e1e6e6a… (all 588 slots each over Q and F4), polar error exactly two first-order terms. Base-field formal odd and char0, geometric char2 uses F4; F831 lower 10. No exact ordinary 11, new global record or full width4/8 claim. Root informed; optional independent scoped audit requested from F.
- F470 864bd150… independent exact C1214 PASS (ordered Q/F4, replay db2a569a…). C1217/C1218 identifies the four width unipotent shears in the true mask stabilizer, reducing to 5×5×25 subset envelopes and 14 mixed tuples, with all surviving pair spaces exact. C1219/C1222 pure/pair/triple prolongation and unfrozen incidence tangent: 4 tuples fail BC Hilbert immediately (including both continuous triple families); 2 more have tangent dim≤149 <150. Unclosed profiles remain. C1225 61ad1940… notes this and linked-polar width8 method; C1214 error is not a regular GL orbit tangent.
- C1226 dbde6c56… proves the C1214 11 bound is sharp **within disjoint linked anchors starting from any two exact six-product halves** in all char. Opposite short rulings prevent a second merge. Not a border-rank lower on the operator.
- C1227 1fa45501… exact Fourier–Motzkin all 156 ordered pairs /756 diagonal charts for simple open-margin mirrored 13+13→25, including asymmetric diagonal mixing under literal short alignment. No feasible chart; cross-error cancellations and non-diagonal flags unresolved. C1228 literal low-short-span subgroup census at 3 modular evals likewise yields no exact 2-short compressed subgroup.
- C1229 b08f030c… excludes direct formal polarized transfer of weak 3n+1 Feig-like count with 3 local output gates per width and <n shared products, through Grassmann limit of the whole shared B span. C1230 generalizes: any literal r-product border tape requires q≥4n−r C-cross-width factors and separately that many B-cross-width factors, so q≥7 in each at width8/25. Physical support model only, not a rank/exponent result.
- C1231 b4d9e2b2… + C1232 b085d2a2… strengthen support count to r+q≥4n+1 if q>0. Width8/25 q≥8 in each mode; at q=8 dual shared bases have one exceptional width and coincide modulo t^m, forcing every shared pole ≥m. F496 independently PASS f60e0213…. Whole formal support only.
- C1233 cba5622e… one shared output gate never improves a split of disjoint full width groups. For full width8/25 with exactly two 4+4 C bridges, C1234 03eb26a4… forces local counts 11+12, near-block B line to order m, and local pole≥2m via C1192. No full upper or lower.
- C1237 a7c09b8e…: both actual local slice images cannot remain seven-dimensional in the two-bridge25 chart, since native width slices contain no rank-one ray. C1238 415267f8… forbids a rank-one repair of a missing native slice in the 11-group; under tightness its shared short heads either coalesce or span the native input ruling. C1239 651a4130… removes tightness from the moving accessibility and coupled coalescence: both shared projected limiting rays lie in the 12-group, and normalized excursions into the 11-group have exactly the same order. No actual 25 tape.
- C1224 exact weight Krylov prolongations through degree four leave the same six fixed rank10 opposed-mask tangent candidates (minimum 150). C1235 full parabolic stabilizer for one-sided width4 trace rank11 reduces envelopes to 3×14×61 and 71 mixed tuples. C1236 continues exact flags/Hilbert. These are frontier reductions, not border lower bounds.
