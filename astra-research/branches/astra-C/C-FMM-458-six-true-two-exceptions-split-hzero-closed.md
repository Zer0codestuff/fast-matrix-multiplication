# C458 · Chiusura e2 split quando tutte le uscite centrali stanno in F

Continua C457. Nessuna binaria ha uscita nonzero in F∩D=0, quindi due triple con centrate rango2 H₁,H₂, supporti comuni U₁,U₂. I cubi e le medie sono in F, dunque sulle slice D² ci sono soltanto gli aggiornamenti λ(f)H₁+μ(f)H₂, e su D³ i due contributi sono sostenuti da U₁,U₂. Quattro ordinarie. P_i idempotenti coordinati; β_i ha rango2, dai supporti disgiunti O_i,I_i. Annoto come prima K,L i due kernel ordinari nella D offdiagonale.

## Direzioni λ,μ indipendenti

Il loro annullatore comune ha un generatore f₀. Poiché la slice β_{f₀} è pura e proviene da quattro ordinarie, f₀ ha al più due coordinate nonzero (il rango è due per ciascuna). Per una sola coordinata vale C457. Se ha esattamente due coordinate nonzero, siano 1,2. La slice pura rank4 rende K=O₃ e L=I₃ (come vettori): i due supporti ordinari sono precisamente O₁+O₂ e I₁+I₂. Per r∈K, H₁(r,·),H₂(r,·) soddisfano i due vincoli nulli dai vertici 1,2. Il sistema ha rango1 (λ,μ sono indipendenti su F e il loro annullatore f₀ sta nel piano 1,2). Quindi le due mappe su K sono multipli fissi della stessa mappa; almeno una nonzero, e dalla combinazione del vertice 3 ogni mappa nonzero è multiplo nonzero di β₃(K,·), che ha immagine I₃ tutta dim2. Per un tale i, U_i=I₃, ma le forme I₃ si annullano su K=O₃: impossibile H_i(K,·) nonzero. Questo include quando una delle due direzioni centrali è P₃ puro e la relativa altra mappa su K è zero.

## Direzioni proporzionali

Scrivi l'aggiornamento come λ(f) H, con H combinazione (nonzero a priori) di H₁,H₂ e λ nonzero. Se λ ha almeno due coordinate nonzero, per ogni r∈K si avrebbe H(r,·) contemporaneamente in due supporti I_i disgiunti, dunque zero. Tutte le β_i(r,·) sarebbero nulle e K=0, assurdo. Quindi λ è puro su un solo vertice, diciamo P₃. Allora β₁,β₂ pure, β₁+β₂ rank4, e ancora K=O₃,L=I₃. Le immagini H(K,·)=β₃(K,·) e H(·,L)=β₃(·,L) sono rispettivamente I₃ e O₃. Ora H ha entrambi i lati in W=U₁+U₂ dim≤4, quindi W è tutta la stella 3, O₃+I₃. Le due eccezioni su D³ mancano dunque l'arco interno 12. Le quattro ordinarie sono esattamente le due coppie da β₁ e da β₂ (disgiunte), con supporti O₁×I₁ e O₂×I₂. Nessuna è consecutiva nel verso di `12,23,31`. I cubi si annullano su D. La vera traccia vale 1: contraddizione.

**Conclusione:** in tutto il ramo e2 split, difetto h_out=0 impossibile. Restano soltanto i casi con qualche uscita centrale fuori da F (il difetto ammissibile è al più3).
