# C-FMM-29 · L'alternanza è ottima per la crescita dello schema C10

Cambiare soltanto l'ordine dei due mezzi turni C10 non può ridurre la crescita esponenziale delle lunghezze. Per `x=1/c>0`, `t=1+2x`, introduci

```
A = [[t,x],[0,1]],   B = [[1,0],[x,t]],
r = (x + sqrt(x²+8x+4))/2 .
```

Il **raggio spettrale inferiore congiunto** di `{A,B}` è esattamente **r**: ogni parola di h mezzi turni ha norma almeno `C(x) r^h` e l'alternanza lo raggiunge asintoticamente. Questo è un limite della sola schedulazione di lunghezze con le guardie C10, non un limite sull'esponente della moltiplicazione matriciale né su altri packing o rilassamenti.

## Antinorma esplicita

Poni `w=t/r`, cosicché `r=w+x=(2w−1)/(2−w)` e `1<w<2`. Con `L=(w,1)` e `R=(1,w)`, definisci le righe

```
L_k = L (A/r)^k = (w^(k+1), w^(k+1)/2 + (1−w/2) r^(−k)),
R_k = R (B/r)^k = L_k con le coordinate scambiate.
```

La funzione `f(v)=inf_{k≥0} min(L_k v,R_k v)` sul cono positivo è crescente, omogenea, concava e confrontabile con `v_1+v_2` (tutti i coefficienti sono positivi e tendono a infinito con k). Dimostriamo `f((A/r)v)≥f(v)` e `f((B/r)v)≥f(v)`. Le immagini `L_k A/r` e `R_k B/r` sono la riga seguente della stessa catena. Per le immagini incrociate basta `L_k B/r` per simmetria:

- `k=0`: `L B/r=R`.
- `k=1`: la prima coordinata di `L_1 B/r` sta in `[1,w]`, e la somma delle due coordinate è almeno `1+w`. Il punto è quindi sopra il segmento `[R,L]`. Il margine della somma è `3(w−1)^3(w+1)^2/(2w−1)^2`.
- `k≥2`: ponendo `z=t^(−k)`, dividiamo tutte le coordinate per `w^(k+1)`. La prima coordinata di `L_k B/r` è fra `w^(−2)` e `w^(−1)`, le prime coordinate normalizzate di `L_(k−2)` e `L_(k−1)`. Alla stessa ascissa, la differenza di ordinata sopra la loro corda è

```
3(w−1)(w+1)(z−1)((2w−1)z−1) / (4(2w−1)) ≥ 0.
```

Entrambi gli ultimi fattori sono non positivi: `z≤t^(−2)<1/(2w−1)`. Ogni immagine incrociata domina quindi una combinazione convessa di righe già nell'inf, sufficiente per l'ineguaglianza quando `v≥0`. `C22_length_antinorm_cert.py` controlla per identità polinomiale i confronti di ascissa, corda e segni, non li campiona. Iterando si ottiene `f(Mv)≥r^h f(v)` per ogni parola M. D'altra parte `AB` ha Perron `r²`, e la ripetizione del round alternato tocca il limite.

Nelle guardie intere C10 si traslano entrambe le lunghezze di `−1/3`: `a+2b−1=(a−1/3)+2(b−1/3)`, e analogamente per l'altra direzione. La ceil dà aggiornamenti almeno altrettanto grandi delle matrici omogenee. L'alternanza ha già upper bound corrispondente con l'errore additivo geometrico. Di conseguenza il termine positivo `3/(32 c²)` nel quoziente **della sola crescita** C10 non può essere cancellato riordinando i mezzi turni a c fisso. Un passo successivo deve cambiare la guardia, l'architettura di packing o il costo di valutazione terminale.

## Guardia con `c` variabile: antinorma comune e limite continuo

Anche variando `c` a ogni mezzo turno non si può avere crescita delle lunghezze più lenta di `∏_i (1+2x_i)^(3/4)` (confronto in una norma fissa), purché rimangano le stesse due guardie. Questo è un vincolo sui soli contributi di crescita/contrazione del modello, non una deduzione sulla complessità di un packing modificato.

Scrivi `A(x)=I+xU` con `U=[[2,1],[0,0]]`, e `B(x)` con U scambiata. Poiché `U²=2U`, `A(x)=exp(τU)` per `τ=log(1+2x)/2`. Definisci

```
F(a,b) = 2/3^(3/4) · (2 min(a,b) + max(a,b))^(3/4) · max(a,b)^(1/4).
```

Su `a≤b`, F si ottiene anche come minimo di `(a+b/2)u + (b/2)u^(−3)` su `u≥1` (e simmetricamente). È crescente, omogenea e confrontabile con `a+b` con costanti assolute. Nel flusso che incrementa la coordinata minore, `d log F/dτ=3/2`. Nel flusso che incrementa la maggiore, con `z=min/max`, l'eccesso sopra `3/2` è esattamente `(1−z)²/[2(1+2z)]≥0`; le formule si incollano al punto di uguaglianza. Integrando a tratti attraversando anche i cambi d'ordine si ottiene `F(v_final)≥F(v_iniziale) exp((3/2)∑τ_i)`. Prima dell'arrotondamento si traslano le due lunghezze di `−1/3` come nel caso fisso.

È dunque necessario innovare geometria della guardia o packing: introdurre passi arbitrariamente variabili non cambia il limite continuo 9/4 **di quel confronto**. Il certificato della derivata è `C22_variable_length_antinode_cert.py`.
