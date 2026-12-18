# C-FMM-45 · Identità ciclica di Strassen come convoluzioni C2 e C3

Questo è un **caso costruttivo** al di fuori della normalizzazione C44: il packing additivo può risparmiare in presenza di cicli corretti non tutti disponibili in ogni canale. Il rango è l'ordinario 7, non un miglioramento finito né una novità rivendicata sulla simmetria di Strassen. La forma qui salva esplicitamente le identità di canale, le supporta su coefficienti interi e dà uno schema per la ricerca su blocchi più grandi.

## Tre convoluzioni su C2 + un prodotto

Per una matrice X poniamo

```
A(X)=(x00,−x10), B(X)=(tr X,x01+x10), C(X)=(−x11,x10).
P_2(u,v,w)= u0 v0 w0 + u0 v1 w1 + u1 v0 w1 + u1 v1 w0.
```

Allora esattamente

```
tr(XYZ) = tr X · tr Y · tr Z
        + P_2(A(X),B(Y),C(Z))
        + P_2(A(Y),B(Z),C(X))
        + P_2(A(Z),B(X),C(Y)).
```

Le identità sono coefficienti trilineari interi; per ricavare l'algoritmo sul prodotto XY mantenendo il prodotto ordinato degli scalari di X,Y, non occorre commutare elementi del ring, si usa la forma per coefficienti. Sopra Q ogni P_2 è una convoluzione di rango 2 via somma/differenza con 1/2, dando rango totale 7. Nelle basi standard, ciascun canale manda una coordinata di matrice a un singolo bin monomiale (o zero), ma **non** ammette tutti i cicli corretti: C44 non lo esclude. Si può anche ottenere l'identità con la trasformazione di Hadamard simultanea e il raggruppamento (M2,M5), (M3,M4), (M6,M7) nella numerazione standard M1...M7.

## Due convoluzioni su C3 + un prodotto dopo estensione

Nelle basi usuali del tensore trilineare, la coniugazione simultanea per

```
J = [[1,1],[-1,0]],   J^3=−I
```

opera sui fattori di Strassen. I sei termini di rango uno sui singoli fattori sono due orbite di tre: `(M2,M3,M7)` e `(M4,M5,M6)`, mentre M1=(tr X)(tr Y)(tr Z) è fisso. Qui la coniugazione è applicata alle matrici dei coefficienti lineari; sul terzo fattore si prende la trasposta della matrice W del decoder standard, coerentemente con tr(XYZ). Il controllo esatto usa le matrici intere J,J^−1, non approssimazioni.

In un'autobase di J su un campo contenente una radice cubica primitiva ζ, la coniugazione divide i coefficienti delle forme lineari in gradi: diagonale 0, fuori-diagonale 1 e 2. La somma dell'orbita `S+J S+J² S` di un seme decomponibile è 3 volte il prodotto convolutivo C3 delle sue tre liste di coefficienti per grado. Questo dà due convoluzioni di rango 3 e un prodotto scalare. In caratteristica 3 o su Q senza estensione non si può dedurre quel rango 7 **dalla diagonalizzazione C3**; la rappresentazione C2 sopra è la via razionale diretta.

Questa struttura si accorda con le simmetrie note di Strassen; ad esempio [Burichenko, On symmetries of the Strassen algorithm](https://arxiv.org/abs/1408.6273) tratta la simmetria di tale decomposizione. Non attribuiamo alla formula un miglioramento di quella decomposizione nota.

**Audit:** `python3 fmm_walsh_witness.py` verifica tutte le 64 entrate per la formula C2 e per ognuno dei passaggi delle due orbite C3. `fmm_walsh_strassen.py` contiene inoltre l'enumerazione esplorativa delle coppie Walsh, non necessaria al certificato.
