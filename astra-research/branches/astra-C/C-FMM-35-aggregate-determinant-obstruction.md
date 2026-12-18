# C-FMM-35 · Ostacolo algebrico unidirezionale con catalizzatori a slice invertibile

Per gli aggregati bilanciati `H_F(b,1)` di C31 con più tipi orientati non esiste degenerazione **dalla moltiplicazione quadrata corrispondente verso l'aggregato**, nemmeno con un catalizzatore arbitrario S che abbia gli ultimi due spazi di uguale dimensione e almeno una slice invertibile sul primo spazio. S non è richiesto semistabile. L'argomento è algebrico; la direzione opposta resta coperta da C34 per catalizzatori semistabili, non da questo certificato.

## Purezza della determinante delle slice

Per un tensore con ultime due gambe di uguale dimensione, la determinante della slice generica è un polinomio omogeneo sulle coordinate della prima gamba. Cambiare basi lo compone con un cambio lineare invertibile e lo moltiplica per una costante. La proprietà “è una potenza N-esima (o zero)” è chiusa: proiettivamente è l'immagine del morfismo `f↦f^N` su uno spazio proiettivo, quindi è chiusa. Per `MM_N⊗S`, il riordinamento della slice arbitraria è `I_N⊗M`, perciò la proprietà vale.

D'altro lato, prendi la slice generica di `H_F(b,1)` e imponi a zero i coefficienti delle modalità A con due etichette diverse `K₂≠K₃` nelle copie 2 e 3. I blocchi rimanenti sono indicizzati da `(K₁,K₂)` e sono, a meno di permutazioni di righe/colonne, `I_(q²)⊗X_(K₁,K₂)` con `q=b^d`; l'identità viene dai due indici non fissati nelle copie 2,3. Per ogni K₂, la matrice quadrata `X_(K₁,K₂)` è il flattening dello stesso tensore generico di coefficienti in gruppi di coordinate

```
righe: γ₁|K₁ e u₂;     colonne: γ₁|K₁c e u₃.
```

Ha dimensione `q²×q²`. Quindi la determinante sul sottospazio scelto fattorizza, a segno, nel prodotto di determinanti generiche elevate a `q²` volte la molteplicità dell'orientazione K₁. Questi fattori sono irriducibili e distinti per partizioni orientate diverse, anche se complementari: scegli due variabili che differiscano in una coordinata di `K₁\K₁′` e nella coordinata u₃. Sono in righe e colonne distinte nel primo flattening, e nella stessa riga nel secondo; possono apparire insieme in un monomio di determinante del primo ma non nel secondo. Etichette K₂ distinte usano insiemi di variabili disgiunti.

Sia m il numero di etichette, e N=`m q²`. Se un'orientazione ha molteplicità `0<s<m`, si vede un fattore con esponente `s q²`, non multiplo di N. Il polinomio intero delle slice di H_F non può essere potenza N-esima perché neppure questa specializzazione non nulla lo è.

## Uso con catalizzatore fisso

Riutilizzare lo stesso S k volte trasformerebbe `MM_(N^k)⊗S` in `H_F^⊗k⊗S`. Sul lato bersaglio si usa la stessa restrizione **sulle etichette tuple** `K₂⃗=K₃⃗`, non un prodotto di k slice specializzate. Il fattore irriducibile relativo alla tupla con quella stessa orientazione in tutte le posizioni ha esponente `(s q²)^k`. Sia S₁ una sua slice invertibile di dimensione dS; restringendo la slice complessiva a quella S₁ fissa, i fattori della determinante vengono elevati a dS. Scegli un primo ℓ con `v_ℓ(s)<v_ℓ(m)`: per k grande `(s q²)^k dS` non è divisibile per `N^k`. Quindi la determinante del bersaglio non è una potenza N^k-esima, mentre lo è quella dell'origine. Contraddizione.

Il caso bare corrisponde al catalizzatore scalare. La prova copre anche S a ultima coppia quadrata con un **blow-up invertibile** della sua slice space: tensorare S con un `MM_q` realizza il blow-up come `I_q⊗M`, quindi produce una slice invertibile e una trasformazione proposta indurrebbe la stessa trasformazione col catalizzatore allargato. Non è affermato il caso di ultime gambe rettangolari o senza blow-up invertibile.
