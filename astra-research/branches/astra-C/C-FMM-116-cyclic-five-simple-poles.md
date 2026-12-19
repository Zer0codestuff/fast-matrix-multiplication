# C-FMM-116 · Esclusi cinque poli semplici nel settore ciclico k=4

Nel settore rank22 razionale ciclico con quattro orbite di taglia3 e dieci cubi fissi, C114 impone almeno cinque tensori semplici 2-adicamente polari. Qui si esclude anche il caso in cui siano esattamente cinque e **tutti** all'ordine 1 (denominatore locale al massimo 2 per ogni termine). Per esattamente cinque poli, la formula dovrebbe dunque usare almeno un polo di ordine ≥2.

## Cinque cubi

Moltiplicando la parte polare per 2, i cinque cubi primitivi devono annullarsi modulo2. I cubi di al più cinque direzioni proiettive binarie distinte sono indipendenti. Infatti, isolando una direzione a, se le altre sono quattro, scegli due b,c con b+c ≠ a (le coppie con b+c=a formano un matching). Esiste una forma lineare che annulla b e c ma non a, e una forma per ciascuna delle altre due direzioni. Il prodotto di queste tre forme isola a fra i cinque cubi. Per meno direzioni si usa la stessa prova o una forma per ciascuna delle altre al massimo tre. Dopo cancellare le copie in coppie, resta un numero dispari di cubi distinti, quindi non una somma nulla. Questa parte è intrinseca ai cubi binari, non usa MM3.

## Un'orbita e due cubi

Al livello polare, bisogna avere O(x,y,z)=a³+b³, dove O è la somma delle tre rotazioni e tutti i vettori sono nonzero. Se a=b, il lato destro è zero, impossibile per O nonzero. Se a≠b, il lato destro ha rank2 e, sul piano di supporto, il flattening delle sue tre slice nonnulle nel primo modo ha ranghi 1,1,2. Il lato sinistro non ha mai questo pattern:
- tre direzioni indipendenti: primo supporto di dimensione3;
- tre uguali: un solo cubo;
- esattamente due uguali: la W ha pattern 1,2,2 sul suo piano;
- tre distinte sul piano binario: scrivendo z=x+y, si ha W(x,x,y)+W(y,y,x), con tre slice nonzero di rango2.

Questo chiude il caso. Le stesse osservazioni restringono i pattern di ordini arbitrari con una orbita e due cubi: non possono essere tutti allo stesso ordine; se solo i due cubi sono al livello più profondo, il loro residuo al livello dell'orbita è una derivata cubica, causando un primo vincolo ulteriore sulle direzioni primitive dell'orbita. Quel sollevamento superiore non è qui chiuso.
