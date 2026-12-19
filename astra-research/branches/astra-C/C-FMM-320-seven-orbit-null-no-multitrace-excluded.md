# C-FMM-320 · L'unico wedge nullo non salva il ramo 7+1 se le altre orbite hanno al più una gamba a traccia attiva
 
In una formula ciclica esterna 7+≤1, supponi esattamente un wedge nullo e che nessuna delle sei orbite con wedge vero abbia più di una gamba a traccia attiva. **Impossibile su ℂ**. Non importa quante gambe siano attive nell'orbita di wedge nullo. Con C186 e C319, segue l'esclusione, in ogni numero di wedge nulli, dell'intero caso senza orbite multi-traccia *fra quelle a wedge vero*.
 
Infatti l'orbita di wedge nullo è una cubica simmetrica su al più due forme. Come cubica binaria, è somma di al più tre cubi con fattori tutti nello stesso spazio di dimensione≤2. Per tre radici distinte, il teorema elementare dei tre punti di P¹ la rende equivalente a x³+y³; per una radice doppia si usa `6 x² y = (x+y)³−(x−y)³−2y³`; la tripla è un cubo.
 
Sostituiscila con tale somma: restano sei orbite vere e al più quattro cubi. Si può applicare C319, ma contando **dimensione dello span** delle uscite della slice con I, non il numero dei cubi: tutte le uscite dei cubi sostitutivi appartengono allo stesso spazio binario, e l'eventuale cubo originale aggiunge al più una dimensione. Dunque la slice con I su F ha rango ≤3, e `9−m≤3` forza m=6. Le sei orbite vere sono tutte attive, ciascuna con precisamente una gamba a traccia attiva, e i cubi sono al più quattro: contraddizione C185, che opera su ℂ.
 
Se c'è una orbita vera multi-traccia oltre allo slot nullo, la medesima disuguaglianza forza almeno cinque orbite vere attive, non dà ancora l'esclusione. Se ≥2 wedge nulli, si applica direttamente C186.
