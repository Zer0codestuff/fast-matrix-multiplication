# Astra F: rango 48 intero di M₄, indice locale del lavoro

**Esito:** non è ancora stato trovato un algoritmo a 48 prodotti su Z o Z₍₂₎. Il rango 48 su Q è noto e qui è mantenuto rigorosamente separato. Tutto il materiale di questo ramo resta sul Mac.

## Esclusioni principali, con ambito esplicito

- F30: i 32 prodotti ancorati DPS201 impongono residuo binario di rango 17; esatta costruzione intera rank49 F21. F33: fino a quattro rilasci ancora rank≥49 nelle fibre specifiche. F34: con cinque rilasci resta una sola orbita dura e il residuo è in [21,22]. F35/F38: censimenti parziali/exterior-saturated dei rilasci superiori.
- F39/F40/F43/F44/F46: restrizioni indipendenti nel nucleo hard-five. Tra le altre, in ogni modo ci sono ≥8 prodotti visibili, la contrazione rank1 pura ha supporto 1 o ≥6, il caso largo richiede ≥9 visibili, e nelle intersezioni piccole dei supporti si impongono ranghi nativi/esterni precisi. Se due singleton, le loro valutazioni incrociate sono divisibili per4 e valgono ulteriori equazioni a precisioni 8/16. Driver mod4 aggiornato; tentativi a 21 hard-five e 22 hard-six finora senza verdetto positivo.
- F41/F42: nessuna singola correzione in un rank47 fissato tra le cinque classi note, nemmeno una fetta arbitraria. Sono esclusi tutti gli split rank48 e tutte le loro componenti di flip a rango48 (83.107 stati non banali, più gli split isolati; zero lift).
- F47/F48/F51: nessuno schema intero a 48 con ≥40 prodotti binari letterali condivisi con uno dei cinque rank47 noti. Censimenti finiti esatti, chart locali e visibilità esplicita dei termini mancanti. F52 generalizza alle sostituzioni con un solo prodotto extra di n prodotti nativi se almeno uno dei tre marginali dei rimossi resta pieno (n≤16), perché in tal caso in realtà si cambiano al più cinque prodotti.
- F49/F52: all'interno dei pairspan dei cinque rank47, la cornice speciale dà 65.488 decomposizioni F₂ a 48, 1.715 classi sotto isotopie/parastrofi standard, tutte non-liftabili mod4. Completi anche i single-extension dei 15 pairspan: 4.062 rappresentanti speciali e 10.099 non speciali (alcuni trasferiti da isotopie certificate), zero lift. Un candidato binario proveniente da Z deve quindi uscire dai confronti per inclusione con tali span.
- F50/F53: estensioni oltre W, inclusi campioni ed esatti sottocasi con due coset esterni. Rank3 nello span speciale censito completamente (20.294 matrici), che consente costruzioni binarie lontane dal W originario. Finora i test modulo4 su questi endpoint sono tutti negativi, senza inferenza sui casi non esplorati.
- Risultati esclusivamente razionali: F37 (quattro assi e certificati dyadici); F45 (nessun flip a fattore condiviso nelle specializzazioni finite dei quattro assi, nessuna sostituzione rank-preserving su due o tre termini nei 19 testimoni razionali controllati). Non attribuire a questi risultati un rango48 su Z.

## Checkpoint esplorativi

- Otto rimozioni in AT47: 314.457.495 scelte censite. 243.331.233 indipendenti e 70.393.534 non indipendenti con almeno una marginale piena, già coperte da F52; restano 732.728 scelte senza marginale piena, 798 tipi, di cui 138 hanno massimo rango marginale 6. Per un raro tipo codim1 (indice 53) sono state enumerate tutte le 4.467 decomposizioni in 8³ e connesse agli split, ma questo non chiude gli altri tipi. Eventuali altre esecuzioni sono nei file dependent_codim1_axis_bucket_8_*.log/.json.
- Percorsi euristici via rango49 a partire da due split rank47, e dalla famiglia globale isolata, non hanno dato lift mod4. Sono campioni, non esclusioni.
- Lo strumento residual_large_integral_lift.py supporta sia il chart 11³ sia la modalità --ambient 16³ (regressione sull'intero rank49, 4.096 equazioni). Se emerge un candidato autentico mod4, proseguire ad almeno mod8/mod16, ricostruire e verificare esattamente tutti i 4.096 coefficienti su Z; un candidato puramente modulare non è un algoritmo intero.

## Ultimi checkpoint: censimento locale completo intorno ad AT47

- F54: corango uno nel modo speciale per tutti e cinque i seed, fino a 17 rimozioni.
- F55: corango uno anche nei due modi non speciali di AT47, fino a 17 rimozioni, chiuso esattamente; prove in corso sugli altri seed.
- F56: i 10 tipi profondi indipendenti da F54/F55, 138 scelte nell'ultima frontiera AT47 a otto rimozioni, sono chiusi. **Nessun rango48 intero con almeno 39 prodotti binari letterali AT47** (314.457.495 scelte coperte). Il rango globale resta aperto.
- AT47 a nove rimozioni: 1.362.649.145 scelte, 9.045 senza alcuna marginale almeno 8 (censimento esatto). La classificazione e il nuovo livello locale sono aperti.

- Soglia ≥39 esatta ora confermata in tre seed: **AT47, KM47, C3**. C3 ammette 72 schemi binari nella sola eccezione profonda (36 schema locali per due posizioni), tutti bloccati modulo4 nell'ambiente. Non confondere assenza intera e assenza binaria. C4/C5 in finalizzazione.
- F57: 9.045 maschere AT47 a nove rimozioni sono 307 tipi, tutti di rango binario locale esattamente 9 con decomposizione minima unica. Test universale a due esterni esclude 5.370 maschere; due tipi Fano dominanti aggiungono 216 esclusioni distinte. Modalità orbitale confermata caso per caso. Prove a un esterno e a kernel simultaneo, code Fano e censimento n=10 proseguono.

- **F55/F56 finali:** la soglia ≥39 è ora chiusa con certificati esatti per tutti i cinque seed AT47, KM47, C3, C4, C5. Il corango uno è chiuso in tutti i modi fino a 17 rimozioni. C3 è il solo tipo profondo osservato con candidati binari disgiunti dagli otto nativi: tutti 72 ambienti sono esclusi a mod4. Resta rigorosamente distinta la domanda del rango 48 globale (non risolta).
