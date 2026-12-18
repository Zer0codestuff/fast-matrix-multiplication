# FMM-F17. Quattro curve razionali indipendenti attraverso il residuo DPS 201

Precisazione di F15: si hanno **quattro** famiglie rank16 razionali esatte distinte nell'8-cubo, tutte passanti per il punto razionale DPS `201`, con tangenti indipendenti modulo gauge. Non segue automaticamente che esista una singola componente liscia di dimensione quattro. Il calcolo formale su Q in quattro indeterminate non rileva ostruzioni fino al grado 7: 325 monomi di gradi 2–7, oltre alle quattro direzioni del grado 1.

Nella carta lineare originale tre dei raggi non erano razionali nella parametrizzazione iniziale. Si cambia parametro prendendo una coordinata fattoriale (y) sul ramo formale; le tre relazioni rilevate sono

- direzione 1: (t=1-y^{-2}), coordinata 49, (y(0)=1);
- direzione 2: (t=4y(1-y)), coordinata 0, (y(0)=1);
- direzione 3: (t=(2y-y^2)/(1-2y+y^2)), coordinata 32, (y(0)=0).

Sostituendo queste funzioni e ricostruendo in (s=y-y(0)), tutte le 384 coordinate sono funzioni razionali. I gradi massimi esatti delle identità dopo denominatore comune sono 39, 30, 42; la direzione 4 era già verificata a grado massimo 24. Non si presume che la relazione provvisoria trovata con le serie sia corretta fuori dal ramo: lo certificano direttamente le identità polinomiali finali del tensore. L'indipendenza delle tangenti discende dalle quattro direzioni di F15 e dal fatto che le quattro riparametrizzazioni hanno derivata non nulla alla base.

Almeno una coordinata di un singolo prodotto è costante non intera su ciascuna curva; questo esclude un punto intero senza rimescolare i prodotti. L'audit di quattro campioni ambientali rank48 con i 32 prodotti fissi dà 4096/4096 equazioni e tre prove noncommutative ciascuno. I campioni non migliorano il rango né danno uno schema intero.

Dati: `rank48-public/4x4x4_48_201_residual_verified_rational_curve_*.json`, report con suffisso `_independent_verification.json` e verifiche full in `*.verify.log`.

L’ostruzione strutturale indipendente per tutte e quattro le curve e le nuove direzioni miste sono in [F18](F18-C-subspace-obstruction-and-mixed-escape.md).
