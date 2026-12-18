# C-FMM-60 · Chiusura anche dei pencil singolari nella firma Klein 2/6/2

Per MM3 con la gradazione Klein di C49 e rango22, **due orbite libere con tutte le orbite piccole attive a grado zero sono impossibili**. Il conto C57 lascia in quel caso unicamente 6 coppie (due per retta) e due punti fissi. C59 ha già escluso due o più pencil regolari; qui si dimostra che **nessun** pencil può essere interamente singolare. Restano firme a due libere con orbite piccole spente al grado0. Non è un lower bound per MM3 generale.

## I lati vettoriali delle coppie sono basi dei due span liberi

Con due libere e due coppie attive in ogni puro vero, ogni prodotto vettoriale deve essere usato (quattro componenti per una dimensione 4). Come in C59, i tre span U_A,U_B,U_C dei fattori grado0 liberi sono 2D e ogni coppia ha i due lati vettoriali dentro gli U corrispondenti.

C'è una condizione più forte: **le due colonne vettoriali delle due coppie in ognuno di quei lati sono indipendenti**. Nel misto (un grado scalare e due vettori 2D) partecipano soltanto le due libere e devono dare rango2. Perciò in ogni grado a, le componenti scalari z_s delle due libere sono nonzero, e i due vettori liberi di ciascuno dei due lati vettoriali di quel grado sono indipendenti: ciascun lato partecipa ad uno dei due misti di rango2 in cui è vettoriale. Nei due zeri puri, su un lato scrivi

```
Σ_(due libere) z_s x_s⊗B_s^0 = −Σ_(due coppie) z_t x_t⊗B_t^0 .
```

A sinistra x_s e B_s^0 formano entrambi coppie indipendenti (per B^0 vale perché le due libere sono indipendenti in ogni fattore grado0, da ciascun puro vero che usa quel fattore in uscita). Quindi a sinistra rango2, e anche a destra le due colonne B_t^0 devono essere indipendenti. Identico sull'altro lato. Ne segue che i due fattori vettoriali grado0 delle coppie generano **tutto** U del lato, non un sottospazio proprio.

## Un pencil singolare forza un vicino singolare complementare

Sia S_C=ann(U_C). Una 2D di matrici 2×2 interamente singolari ha immagine comune linea o kernel comune linea. In tr(XYZ), se S_C ha immagine comune linea c0 nel vertice C, scrivi Z=c0 a*: la proiezione diventa `a* X(Y c0)`. Ha rango di flattening 4 sul lato X e dipende su Y soltanto dalle due componenti di Y c0. Della decomposizione grado0 restano alla proiezione soltanto le due coppie di tipo scalare C e i due fissi (quattro addendi). Il flattening X di rango 4 forza i quattro fattori X indipendenti su questa proiezione; dunque ognuno dei quattro fattori Y appartiene allo spazio delle due componenti di Y c0. Le due colonne Y delle coppie sono una base di U_B per il lemma precedente, e quindi **U_B è esattamente quello spazio**, cioè S_B sono tutte le Y che annullano c0, con kernel comune. Inoltre i **due fissi** hanno entrambi il fattore B in U_B.

Dualemente, se S_C ha kernel comune, il vicino S_A ha immagine comune la retta kernel di S_C, e i due fissi hanno il fattore A in U_A. Ruotando i fattori si ottengono implicazioni analoghe su tutti i vertici.

## Contraddizione con i due fissi

Se esiste un pencil singolare, possiamo dunque considerare a meno di rotazione/doppia dualità S_C a immagine comune e S_B con kernel quella stessa linea. S_A non può essere singolare: se avesse immagine comune forzerebbe S_C a kernel comune (S_C è di dimensione2, quindi non può avere entrambi); se avesse kernel comune forzerebbe S_B a immagine comune. Perciò S_A è regolare.

Dall'implicazione di S_C si ricava che i fissi hanno fattore B in U_B; dall'implicazione duale applicata a S_B si ricava che i fissi hanno anche fattore C in U_C. Proietta simultaneamente su S_A e S_C: tutti i non fissi si spengono, perché ciascuna coppia ha almeno uno di quei due lati vettoriali dentro il rispettivo U, e le libere si spengono evidentemente. Si spengono però anche i fissi sul lato C. Questo predice un tensore **zero**, impossibile: S_A contiene un'invertibile, S_C è non nullo e si può scegliere Y per rendere nonzero tr(XYZ). Contraddizione.

Dunque nessun pencil singolare, e C59 esclude il caso regolare. Va distinta questa prova dal caso con una piccola spenta: lì in certi misti può contribuire la piccola e cade l'indipendenza forzata delle due colonne libere, il passaggio cruciale del lemma.
