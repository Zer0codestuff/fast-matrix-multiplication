# C673 · Ballard decuple 0 escluso a rank9 sopra C

**304/306** classi residue certificate. Restano soltanto **115 e 119**. Non è un lower bound globale per MM3, né una formula rank22. Tre slice rank1 effettive e indipendenti (C660) ⇒ scambio simultaneo di basi C655 ⇒ core 4×5×6 con rank≤6, con matrix raw C660. Scrivi x,y,z,t per le quattro slice e a,b,c per gli shift. Se il lato 6D è conciso, la sua immagine deve essere generata da punti rank1. Per un vettore k di coordinate su quel lato, fra le cinque forme della sua immagine ci sono due combinazioni
`A x+B z` e `A x-C y+B t`, dove A=k₁+k₃−k₅, B=k₂+k₄−k₅, C=k₀+k₁+k₃. Chi è rank1 deve avere B=0 per proporzionalità: span≤5, contraddizione. Quindi serve un kernel comune.

Per un vettore comune A=B=C=0. Ponendo h=k₂/k₁, q=k₅/k₁ (k₁ non può essere zero dalle equazioni delle righe 2,3), si ottiene
`a=-h t-q y, h b=h t+(q−1)y, q c=(1−q)x+(h−q)z`.
In particolare q≠0; il kernel comune è unidimensionale (h,q fissati dal primo shift a).

## h≠0: estensione commutante di ampiezza uno

Il core quoziente è quadrato 5×5; determinante `y(h z+x)(h t+q y−y)(−t x+x z−y z)/(h q)` nonzero. Se fosse rank≤6, dopo normalizzazione per una slice invertibile i tre operatori (modulo l'identità) sarebbero compressioni di matrici diagonali simultanee in dim6. Infatti si normalizzano i sei termini rispetto a una slice generica con tutti i coefficienti attivi, e modulo l'unico complemento si ottengono blocchi `[[A_i,u_i],[v_iᵗ,w_i]]` commutanti. Quindi i commutatori di A_i sono `u_jv_iᵗ−u_iv_jᵗ` e il loro span complessivo di righe e colonne ha dimensione≤3. Omogeneizzando con l'aggiunta, i minori 4×4 devono annullarsi su tutte le slice base, anche singolari per identità polinomiale.

C669/C672 rigiocano tre minori espliciti del blocco dei commutatori, con numeratori a scala nonzero
`(h+1)²(h+q−1)^4`, `(2h+1)²(−h+q−1)^4`, `(h−1)²(3h+2q−2)^4`.
Se h=−1 il secondo forza q=0, vietato. Altrimenti il primo impone q=1−h e il secondo h=−1/2, ma il terzo non è zero. Audit C672 ricostruisce indipendentemente i tre minori.

## h=0: q=1, a=−y, c=−z
Dopo eliminazione del kernel comune e un cambio lineare delle cinque variabili di ingresso (s,r,p,v,w), il vero core è
`(z r−x w, xp+zv, b r, tr−ys, (x−y)p+tv−xw)`.
Nel quarto output, `tr` denota il prodotto della variabile t per r, **non** una traccia.

**Se b≠0:** il terzo output br è slice rank1. Scambialo nella formula ipotetica e rimuovilo: rimangono quattro forme di output, con shift arbitrari `λ_i br), di rank≤5 e input dim5. Questo input è conciso per ogni shift: con r=0 il kernel comune è banalmente zero; con r=1, modulo b, le forme z−wx e t−sy non possono entrambe essere zero (z,t indipendenti modulo x,y). Nel luogo rank1, con r=0, la proporzionalità delle quattro forme lascia soltanto le rette s e w (se w≠0, o₀ è x e forza s,p,v=0; se w=0, t e z impediscono v≠0, e x e x−y impediscono p≠0). Con r=1 lavora modulo b. Se b∈span(x,y) allora z−wx,t−sy sono indipendenti. Altrimenti x,y restano indipendenti nel quoziente, e i coefficienti residui Z,T delle immagini di z,t modulo x,y non sono entrambi nulli.
- Se Z,T≠0, la proporzionalità di z−wx e t−sy fissa w,s univocamente, e px+vz forza p=−wv.
- Se Z≠0,T=0, t−sy deve essere zero nel quoziente, fissando s. La forma (p−w)x−py+vt deve essere zero ⇒ p=sv (e p=w).
- Se Z=0,T≠0, z−wx deve essere zero, fissando w; px+vz deve sparire ⇒ p=−wv.
Dunque (p,v) stanno in una retta per ogni scelta di b, così tutti i punti rank1 generano al più 4 dimensioni (≤2 sulla proiezione r,p,v più le due coordinate s,w), contro il rank5 saturo.

**Se b=0:** il terzo output è zero. Le due slice rank1 effettive in s e w sono indipendenti. Scambiale simultaneamente e rimuovile ⇒ core 4×4×3 di rango≤4; con A,B forme lineari arbitrarie nei tre parametri r,p,v, la matrice su x,y,z,t è
```
B    0    r    0
p    0    v    0
0    A    0    r
p+B  -p   0    v
```
Le due modalità 4D sono concise (bastano i coefficienti di z,t per l'output, e le righe 1,3 per l'input). Il determinante è a segno `(Av+rp)(Bv−rp)`. Deve spezzarsi in quattro lineari. Quindi se B=b₀r+b₁p+b₂v, il determinante Hessiano del secondo quadratico impone b₂=−b₀b₁ e il fattore r−b₁v. Su quell'iperpiano le righe 1 e3 forzano ogni coordinata di un eventuale kernel destro comune a zero (i coefficienti p,v sono indipendenti); minore −1 rigiocato in C671. Contraddizione.

Perciò il core rank6 e il decuple rank9 sono impossibili. Replays C660, C669/C672, C671. Nessun upload.
