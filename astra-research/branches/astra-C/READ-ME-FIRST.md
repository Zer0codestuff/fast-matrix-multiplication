# Ramo Astra C, Fast Matrix Multiplication

- **C17, nuovi limiti finiti:** sostituzione parametrica 5→4 al bordo LITA prima del batching, ottenibile con quattro flip già leciti e una fusione. Per la famiglia primaria doppio taglio il limite scende a `R−16d−2`; 26 file razionali salvati e verificati globalmente con 8.929.499.792 Brent e 78 prove non commutative. Tutti −1 vs la chiusura locale precedente; 44 ulteriori formati derivati, 70 totali. Leggere `C-FMM-17-symbolic-boundary-bridge.md`, `C-FMM-17-final-summary.json` e `C-FMM-17-closure-changes.csv`. Nessun file nella sottocartella `quarantined_failed_basis_conversion` è un risultato.

- **C10, risultato asintotico costruttivo:** identità di ricorsione razionali esatte senza conversione di Bini al limite noto 9/4, grazie a C07 e C09; scelta asimmetrica delle due lunghezze cancella il termine 1/c e dimostra `log lato = O(δ^−7/2 log²(1/δ))` per esponente 9/4+δ. Tre candidati finiti controllati con logaritmi delimitati da frazioni esatte: log₂ lato ~668.940 (τ=2,5), 2.363.837 (2,4), 63.837.340 (2,3). Le basi sono astronomiche; non segue un programma pratico né un primato assoluto.
- **C07:** doppia trasposizione conserva la direzione dell'errore Mid→Full; un peso fisso rende il packing bilanciato esatto. I 397.764 coefficienti secondari furono provati agli interi oltre ai 3.604 locali. Esiste una versione aggregata senza separazione, ma si dimostra che la sua simmetria `a↔b` fallisce per `a=1` e `b≥2` tramite ranghi di slice.
- **C09:** Taylor a griglia, esattezza per supporti di grado totale fisso, conteggi di padding. Prior art: Lü contiene la mappa triangolare locale; il principio astratto di strati che rimuovono degenerazioni è già in Alman–Williams e in Li. Il confronto Shpilka è circoscritto alla sua parametrizzazione pubblicata; non rivendichiamo un esponente nuovo né una priorità generale.
- **C11:** estensione rettangolare esatta ma subottimale, con limite di questo profilo anche dopo prodotti tensoriali e padding. La frontiera nota arriva fino a 1/2 per la dualità; questo ramo dà 4/9, quindi nessun record.
- **C01–06 e C08:** ostacoli a esattezza univariata e omogeneizzazione same-left, analisi LITA senza nuovo rango, separatore preliminare di bordo e comparatore di parametri Bini.

Gli audit sono in JSON e gli script Python nella cartella. I file JSON sono preservati creando con open('x'); per rigenerare un audit senza alterare lo storico, copiare lo script e i suoi import in una directory di replay, oppure cambiare il nome del risultato nel proprio replay. Gli script di certificazione verificano numeri finiti tramite limiti razionali dei logaritmi, non materializzano l'identità astronomica completa. D05 del ramo D è stato ricontrollato indipendentemente (seconda proiezione, Γ, ordine dei limiti). Nessuna pubblicazione o caricamento; solo salvataggio locale.

- **C23–C25, sei tagli e fino a tre bordi disgiunti:** `C-FMM-23-two-borders-9124.md`, `C-FMM-24-commuting-gauges-and-local-barrier.md`, `C-FMM-25-sixth-pivot-9121.md` (estensioni a 9120 e 9118). La soglia verificata confrontabile con la chiusura cumulativa C17 9124 è **9118** per `22×28×28`.
- **C26, completamenti simultanei e trasferimento sparso:** `C-FMM-26-simultaneous-six-cut.md`. Famiglia certificata `R_LITA−48d−44` per `⟨2d−6,2d,2d⟩`, d≥11; 24 formati migliorati nel confronto cap64. File verificati a 9116, 13368, 15906, 21886 e 25360.
- **C27, settimo taglio:** `C-FMM-27-seventh-restrictions.md`, due nuove famiglie `R−54d−66` / `R−57d−17`, tre schemi esplicitamente verificati e 11 miglioramenti incrementali cap64 rispetto a C26.
- **C28:** `C-FMM-28-eighth-exploration.md`, progressione a 8 tagli; i primi tre materiali verificati non battono la chiusura che comprende C27.
- **C29, schedulazione asintotica:** `C-FMM-29-optimal-length-schedule.md`, antinorma esplicita e ottimalità dell'alternanza sotto tutte le parole di mezzi turni C10, non una barriera per altri packing.
- **C30:** `C-FMM-30-balanced-aggregate-orbit-obstruction.md`, l'aggregato bilanciato uniforme C07 non ammette lo scambio delle lunghezze nemmeno per degenerazione dello stesso formato o su potenze/padding uguali specificati.
- **C31:** `C-FMM-31-aggregate-classification.md`, per collezioni arbitrarie di partizioni bilanciate lo scambio dell'aggregato a stesso formato è possibile solo con un unico tipo orientato; include il caso con due orientazioni complementari.
- **C32:** `C-FMM-32-exact-triangular-poset.md`, intervalli esatti del kernel locale e prova di ottimalità dello strato centrale fra le maschere di coordinate C07 nei giri a supporto completo.
- **C33:** `C-FMM-33-integral-pencil-localization.md`, i tre pencil C26 condividono una 5→4 integrale; scope esplicito per C26/C27 su anelli localizzati e nuovi file a denominatori ridotti.
- **C34:** `C-FMM-34-catalytic-aggregate-obstruction.md`, la non-equivalenza C31 non si può riparare con un catalizzatore arbitrario per isomorfismo, né con un catalizzatore semistabile per degenerazione.
- **C35:** `C-FMM-35-aggregate-determinant-obstruction.md`, purezza della determinante delle slice: ostruzione da MM verso l'aggregato con qualunque catalizzatore a slice invertibile, anche instabile.
- **C36:** `C-FMM-36-exact-univariate-sharp-window.md`, con uno stesso A la guardia univariata esatta si rafforza a `cT≥2s+a−1`; corrisponde alla lunghezza della finestra sicura nello schema positivo C32.
- **C37:** `C-FMM-37-precoded-full-sharp-window.md`, estensione a precodifiche lineari invertibili arbitrarie e nuova guardia incondizionata anche per precodifiche singolari mediante soppressione iterata.
- **C38:** `C-FMM-38-moving-divisor-guard.md`, rimozione dei fattori fissi e test di più divisori mobili incrementano la guardia universale a ceil((a−1)/2) in regime bilanciato.
- **C39:** `C-FMM-39-mixed-no-conversion.md`, con sorgenti anche miste Full/Mid uno slack sotto a−1 obbliga a separare i due tipi; costo di conversione rafforzato dal numero di sorgenti richieste.
- **C40:** `C-FMM-40-mixed-singular-conversion.md`, costo quantitativo di conversione anche con precodifiche singolari; a slack zero i tipi restano separati senza invertibilità.
- **C41–C42:** `C-FMM-41-sharp-one-source-construction.md` chiude esattamente la guardia a una sorgente; `C-FMM-42-interleaved-even-rectangular.md` dà una vera intercalazione geometrica di due orientazioni rettangolari con capacità fino a 2× della griglia di celle, senza interpolazione.
- **C43:** `C-FMM-43-three-sided-monomial-barrier.md`, barriera alla trasposizione su tre lati per shift monomiali anche in degenerazione, con fattore di larghezza del tensore interno.
- **C44:** `C-FMM-44-normalized-multi-channel-barrier.md`, il riallineamento ciclico separa anche canali monomiali multipli con ampiezze corrette separabili; individua un costo per aggirare la barriera.
- **C45:** `C-FMM-45-strassen-two-convolution-forms.md`, testimone costruttivo fuori da C44: Strassen come 3 convoluzioni C2 + un prodotto o due C3 + un prodotto.
- **C46:** `C-FMM-46-orbit22-grade3-search.md`, 243 equazioni per 7 orbite interne C3 più un fisso su MM3, esclusione esatta della versione monomiale e pilot denso non certificato.
- **C47:** `C-FMM-47-sparse-orbit-asymptotic-barrier.md`, vincolo asintotico m^(3/2)√(k_A k_B k_C) per copertura di orbite graduate, ottimo localmente; rango ≥n^(5/2)/k^(3/2) nel modello.
- **C48:** `C-FMM-48-extremal-orbit-cancellation.md`, caratterizza i semi extremali di C47 come brick, esclude l’uguaglianza e misura il costo delle sovrapposizioni via riallineamento.
- **C49:** `C-FMM-49-klein-orbit22-obstruction.md`, esclusione anche densa della firma di rango22 ottenuta togliendo il singleton dal Laderman, usando i gradi Klein e la rigidità Strassen.
- **C50:** `C-FMM-50-klein-signature-extremes.md`, il cubo dei pattern veri con rigidità locale esclude anche le firme Klein con 1 o 5 orbite libere al rango22.
- **C51:** `C-FMM-51-klein-sat-relaxation.md`, quattro ulteriori firme Klein escluse da SAT di supporto e proporzionalità (SMT-LIB locale).

- **C52:** `C-FMM-52-klein-grade-zero-rigidity.md`, estende l’esclusione di rango22 nei casi Klein con blocco Strassen minimo e 3 o 4 orbite libere tutte attive al grado zero.
- **C53:** `C-FMM-53-klein-exact7-responsive-budget.md`, rilassamento esatto delle aggiunte Klein chiude tutte le firme con blocco Strassen minimo e libere tutte attive, anche due libere.

- **C54:** `C-FMM-54-klein-four-free-exclusion.md`, tutte le firme di rango22 con quattro orbite libere Klein sono escluse, anche con otto proiettati grado0; prefisso Q esatto per 96 equazioni conferma che il primo grado da solo non basta.
- **C55:** `C-FMM-55-three-free-regular-prefix.md`, tre libere/tutti i piccoli a grado0 forza le cinque coppie (2,2,1); prefisso razionale a parametro per il caso residuo.
- **C56:** `C-FMM-56-threefree-brick-exclusion.md`, chiude la firma Klein con tre libere e cinque coppie tutte al grado0: forma normale simbolica, 16 branche generiche e 12 speciali senza completamento.
- **C57–C58:** `C-FMM-57-general-gradezero-resource.md` restringe i profili anche con grado0 non minimo; `C-FMM-58-three-free-complete-exclusion.md` chiude tutte le firme Klein a 22 con tre libere. Restano solo due libere.
- **C59:** `C-FMM-59-two-free-regular-pencils.md`, esclude la firma 2/6/2 tutta attiva quando due pencil complementari sono regolari; i singolari restano.
- **C60:** `C-FMM-60-two-free-all-small-active-exclusion.md`, chiude anche i pencil singolari della firma Klein 2/6/2 tutta attiva al grado0.
- **C61:** `C-FMM-61-six-pairs-active-eliminated.md`, chiude la firma 2/6/2 anche spostando arbitrariamente i fissi, se tutte e sei le coppie restano attive al grado0.
- **C62:** `C-FMM-62-klein-equivariant-rank.md`, chiusura esatta assistita dal calcolo: lunghezza equivariante 23 per la specifica azione Klein interna di Laderman. Non il rango MM3 generale.
- **C63:** `C-FMM-63-other-faithful-klein-actions.md`, classifica le dieci azioni fedeli e altri due minimi equivarianti esatti (27,26), con un’impalcatura di ricerca per TTT.
- **C65:** `C-FMM-65-single-involution-after-klein.md`, rompe il Klein a una sola involuzione, esclude 11 coppie e vincola esattamente la firma 10+2, con pilot su seed Laderman.
























