# C749 · Type II skew raw3: chiusi anche i fattori dipendenti con coordinate nulle

Contesto complementare a C748. Si ha F raw nonzero ∝β w L, β,w indipendenti, β,L indipendenti, L∈span(β,w). Sull'asse esterno visibile z (radicale skew) la cubica non dipende dalla coordinata Z, H(z,·)=H(·,z)∥β e H(z,z)=0. Supponi che almeno una delle sei valutazioni raw su z sia zero. Ciascun prodotto raw nonzero ha grado in Z pari al numero dei suoi fattori che vedono z. Poiché i massimi termini in Z devono cancellarsi ed entrambi i prodotti sono nonzero come polinomi (se uno fosse zero l'altro non potrebbe dipendere da Z, e il raw z sarebbe visto soltanto dal blocco nullo; in quel caso, vedi osservazione finale), il numero è lo stesso m, 1 oppure 2. La carta m=3 era C748.

## Due fattori mobili in ciascuna tripla

Il coefficiente Z² allinea le forme ferme. Normalizzo le due triple in ordine ciclico come `(p₁(Z+m+A), p₂(Z+m−A), r ℓ)` e `(q₁(Z+m+B), q₂(Z+m−B), s ℓ)`: i due m uguali seguono dal coefficiente Z dopo la cancellazione principale. Il valore H(z,z)=0 impone Γ₁p₁p₂+Γ₂q₁q₂=0; dal coefficiente Z² segue quindi r=s. Scrivi Π=Γ₁p₁p₂≠0. Le righe H e Hᵗ su z sono, a fattore comune 1/3,

```
Π(B−A)+r(Γ₁p₂+Γ₂q₂)ℓ,
Π(A−B)+r(Γ₁p₁+Γ₂q₁)ℓ.
```

La loro uguaglianza forza B−A∥ℓ. Di conseguenza il cubico F∝ℓ(B−A)(B+A) ha ℓ doppia; poiché β e w,L distinguono β da entrambi, si deve avere ℓ∥w, L∥w e `B+A∥β` indipendente da ℓ. Entrambe le righe sopra stanno in span(ℓ), ma devono stare in span(β), quindi sono nulle. Il bilancio pesato su Z dà Γ₁(p₁+p₂)+Γ₂(q₁+q₂)=0. Nella stessa relazione sulle altre coordinate, il coefficiente indipendente B+A dà Γ₁(p₁−p₂)+Γ₂(q₁−q₂)=0. Dunque Γ₁p_i+Γ₂q_i=0 separatamente, e la prima riga si riduce a Π(B−A) nonzero. Contraddizione.

## Un fattore mobile in ciascuna tripla

Ruota i fattori mobili al primo posto. Il coefficiente Z allinea le due forme ferme via fattorizzazione; assorbendo le scale nelle prime forme e nei nomi A,B, normalizza f=(p(Z+L₀),A,B), g=(q(Z+M₀), r A,s B) o i due indici finali invertiti. Il bilancio su Z dà q=−λ p. Se A,B proporzionali, scrivi f=(p(Z+L₀),aA,bA), g=(q(Z+M₀),a'A,b'A), con a,b,a',b'≠0. Il cubico è ∝A²(L₀−M₀); fattore doppio A∥w e L₀−M₀∥β. Ma entrambe H(z,·),H(·,z) sono su A e devono essere zero; questo impone a'=a, b'=b. Il bilancio sulle altre coordinate forza L₀−M₀ proporzionale ad A, contraddizione (cubico puro).

Se A,B indipendenti ci sono due ordini:

- **Stesso ordine**, H(z,·) su A e H(·,z) su B, quindi entrambe zero, r=s=1. Scrivi t=Z+L₀; il bilancio implica `p(M₀−L₀)=2(A+B)/Γ₁`. Segue
  `H=(2/3)(−A⊗A−B⊗B−2B⊗A+A⊗B)` e `F=−2(A+B) A B`. Il suo skew è `2 A∧B`. Il wedge raw è zero perché i due wedge, dello stesso ordine, hanno pesi opposti dal termine Z. β,w devono essere due fattori distinti tra A,B,A+B; resta un terzo fattore. Prendili per coordinate X=β e Y∥w, con le scale dei tre fattori scritte. In qualunque delle sei combinazioni la restrizione H sulla retta `X=0` vale `H_YY=−2/3` (in Y scelto dal fattore), la skew vale d=±2 in quelle coordinate, e `F∥XYZ` qui significa coefficiente ±2 del prodotto dei **tre fattori** (in realtà il terzo è dipendente). Dal cubico `F+3X(dY)L_actual=0`, L_actual è ±1/3 del terzo fattore, il cui coefficiente di Y è ±1/3.
- **Ordine opposto**, H(z,·)=H(·,z) forza r=s=−1: g=(−λ p(Z+M₀),−B,−A). Dal bilancio `p(M₀−L₀)=(1−1/λ)(A+B)`. Il cubico F=−(Γ₁−Γ₂) (A+B) A B nonzero implica λ≠1. La riga H(z,·)=Γ₁ p(A+B)/3 rende β∥A+B, e w è A o B. In X=A+B,Y=A (o Y=B), si ottiene ancora `H_YY=−(Γ₁+Γ₂)/3=−2/3`, skew d di modulo algebrico ±(Γ₁−Γ₂), e L_actual è ±1/3 dell'altro fattore, coefficiente di Y ±1/3.

In entrambi gli ordini usa la coordinata T proporzionale a b₃ come in C739. Sul sottospazio delle direzioni coordinate X,Y,T (fissando Z=0), il Gram fisico ha determinante `−H_YY=2/3` (la sola nuova colonna T è il prodotto simmetrico T⊗X+X⊗T; il termine d Y⊗X non cambia il determinante). L'alternante fisico lì viene esclusivamente dal pezzo `2T∧X∧L_actual` della wedge ordinaria; il raw non vede T. Il suo quadrato vale 4/9, invece l'identità sl₂ richiede `−2 det Gram=−4/3`. Contraddizione per entrambi gli ordini.

## Osservazione: un prodotto raw nullo identicamente

Se un prodotto fosse il polinomio zero su U, la sua tripla potrebbe avere una **forma identicamente zero** su U (non soltanto su z). Il prodotto dell'altra tripla allora coincide con F e dunque tutte le sue forme appartengono al piano trasverso span(β,w), per fattorizzazione e indipendenza di Z; quella tripla annulla z interamente. Il primo blocco conserva al massimo due forme. Se sono indipendenti, il suo skew su U è un bivettore nonzero definito dalle due forme; deve appartenere a ∧²span(β,w) perché sia lo skew totale sia quello del blocco nonzero vi appartengono. Quindi tutte e due le forme uccidono z. Se i due superstiti sono proporzionali nonzero, il loro unico arco nel pairing dà `H(z,z)=const·h(z)²`; la condizione H(z,z)=0 impone h(z)=0. Se sopravvive una sola forma, il bilancio pesato delle sei forme valutato in z la forza a zero. In ogni caso la raw di z sarebbe zero, impossibile. Se entrambi prodotti zero contraddicono F nonzero. È quindi giustificato il confronto dei gradi su Z.

Con C748 questo chiude **tutti i fattori dipendenti** della Type II skew raw3. Rimane il cubico con tre fattori indipendenti (C734 soltanto carta aperta) e la compatibilità fisica relativa; nessun claim globale sul rank22.
