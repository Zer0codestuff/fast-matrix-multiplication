# C-FMM-33 · Un unico core integrale e uno scope di caratteristica esplicito

I tre pencil C26 hanno **lo stesso core con coefficienti interi**, in basi prese direttamente da fattori dei cinque termini originali. Nel vecchio ordine `[14,16,15,23,0]` e ordine trilineare `(C,A,B)` si prendono C dai termini `(0,2)`, A dai `(0,1,2,4)`, B dai `(0,1,2,3)` (posizioni 0-based nella cinquina). Chiamiamo le basi `(X,Y)`, `(e0,e1,e2,e3)`, `(f0,f1,f2,f3)`. I cinque termini, con i pesi originali nella gamba A, sono

```
X e0 f0 + X e1 f1 + Y e2 f2 − Y(e0+2e1+e2)f3 + (X−Y)e3(f0−f1).
```

Con `U=f0−f1`, `W=e0+2e1`, si sostituiscono con

```
X(e0+e1)(2f0−f1) + Y e2(f2−f3) − Y W(U+f3) + (X−Y)(e3−W)U.
```

È solo bilinearità: `e0 f0+e1 f1=(e0+e1)(2f0−f1)−WU` e `X=Y+(X−Y)`. Non serve diagonalizzare né dividere, e non serve che le forme scelte restino indipendenti in specializzazione. `C-FMM-33-localization-pencils-k3.json` verifica in Q(m) i tre core nelle basi dei fattori originali; `C22_integral_pencil_identity.py` riconta i 32 coefficienti del ripiazzamento, `C-FMM-33-integral-pencil.json` è il dato. Per il settimo taglio misto C27 il pivot fresco B è precisamente `2f0−f1` del primo di questi quattro termini; attesta lo stesso fattore che usciva dal pencil razionale (`fresh_scale=1`, determinanti pivot 1,1 in `C-FMM-33-localization-mixed-basis.json`).

## Anello di validità

Per d intero ≥11 poni `D=6d(d−1)(d−2)` e `R=Z[1/D]`. Le formule LITA hanno denominatori composti solo da 2,3,d,d−1,d−2. Il completamento A ha determinanti di blocco `−(d−2)^8,−1`, quello C det 1,1. Questi sono anche i fattori del determinante della **matrice piena** (il determinante del blocco uniforme moltiplicato per quello standard alla potenza m−1, con m=d−6), quindi non occorre dividere per m nemmeno se la caratteristica divide m: l'inversa reale dei pivot si può prendere per aggiunta. Ghost C usa pivot −1; i coefficienti del gauge A sono in R e anch'esso ha pivot −1. L'identità dei tre bordi sopra è integrale. Dunque la formula C26 `R_LITA−48d−44` e la formula mista C27 `R_LITA−57d−17` valgono già come identità bilineari su R, e si specializzano in ogni campo di caratteristica che non divide D. L'omogenea C27 `R_LITA−54d−66` richiede in più d−4 invertibile, dal determinante `−(d−4)(d−2)^3`. Non ne segue un algoritmo con le stesse somme per i primi cattivi.

## Testimoni più semplici e limite del riscalamento diagonale

- `22x28x28_m9116_C22_integral-pencils_Q.txt.gz`, digest `fa45fcb8e4b2e4a3b37570616eb62f5698551a373df4296d319a781892ad9868`. Denominatore comune **244.914.388.992** invece di 693.352.635.236.352 (rimossi i fattori di chart **19,149**); 297.493.504 coefficienti Brent, zero violazioni, tre blocchi esatti.
- `34x40x40_m25360_C22_integral-pencils_Q.txt.gz`, digest `216bec8471047a920b47067fcfc91180ce363766ea42d15ced2e2327bbbd41b5`. Denominatore comune **103.684.375.296.000** invece di 60.240.622.046.976.000 (rimossi **7,83**); 2.959.360.000 Brent, zero violazioni, tre blocchi esatti.

I primi rimanenti nei due file non si possono togliere con un semplice riscalamento diagonale stabilizzante il tensore MM e redistribuzioni scalari interne al termine. Su un ciclo di coordinate fisiche `(i,j),(j,k),(k,i)`, i tre fattori diagonali si cancellano **per ogni singolo prodotto**. Per ciascun primo residuo lo scout trova un prodotto e un ciclo con coefficiente di valutazione p-adica negativa; il caso `22×28×28` ha esempi `1/2`, `−1/24`, `−71/168`, `−25/312` rispettivamente per 2,3,7,13. File `C-FMM-33-torus-denominators-*.json`. L'ostacolo non esclude altri cambi di basi del tensore, altre decomposizioni o una costruzione specifica in caratteristica 2/3.
