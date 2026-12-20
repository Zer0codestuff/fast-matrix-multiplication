# C677 · Ballard decuple 119 escluso a rank9 sopra C

**305/306** classi residue certificate. Resta soltanto **115**. Non è un lower bound globale per MM3, né una formula rank22. Il metodo usa una sostituzione a blocchi e, nella carta eccezionale fissa, un secondo scambio simultaneo di tre slice rank1.

Due slice rank1 effettive e indipendenti nel modo 1 (C660) ⇒ scambio C655 ⇒ core 4×6×6 rank≤7. La matrice shiftata, riordinando le righe 0,1,3,2,4,5 e scrivendo x,y,z,t, ha forma a blocchi `[[A,0],[C,D]]`. Il blocco D, dopo una somma di righe e una sottrazione di colonne, è
`[[x,z,0],[y,t,0],[0,0,y−x]]`.
Ha rango tensoriale almeno5: la sua slice rank1 dell'ultimo input può scambiarsi nella base, e rimuovendola e proiettando le prime due uscite resta il blocco generico 2×2 il cui rango è 4 per flattening.

Se le tre uscite superiori sono concise, un'ipotetica formula rank7 ha tre termini con proiezioni top indipendenti. Esiste una proiezione delle uscite sul blocco basso che è identità sul bottom e annulla quei tre termini (sottraendo il lift dalle proiezioni top). Sugli ingressi destri il tensore è già tutto bottom, perché il blocco top-right è zero. Quindi D avrebbe formula con al più 4 termini, impossibile. Le tre uscite top sono concise eccetto la carta a=t,b=0: somma le tre colonne di A, ottenendo (0,x+z,y+t), quindi una relazione top ha solo la prima coordinata e questa richiede che la prima riga sia zero.

## Carta eccezionale fissa
Tolto il primo output nullo, C676 ricostruisce tre slice rank1 indipendenti in modalità di input: colonne 2,5 e somma 1+2 (0-based). Scambiale simultaneamente; se il core aveva rank≤7 occorrerebbe un ulteriore core rank≤4 in tre variabili r,p,q di input (colonne originali 0,3,4). Con shift lineari A,B,C arbitrari in r,p,q, le cinque uscite di quest'ultimo core sono
`r(t+x)+C(z−t), r(t+y)+A t, p x+q z, p y+q t, −r(t+x)−p x−q t+B(y−x)`.
Per rank≤4 c'è una relazione simultanea ℓ sulle cinque uscite. Sommando i coefficienti di x e y, e poi usando z e t, segue
`ℓ₀+ℓ₁=ℓ₂+ℓ₃=ℓ₄,quad ℓ₀ C+ℓ₂ q=0,quad ℓ₁ A=0,quad ℓ₁ r+ℓ₃ p+ℓ₄ B=0`.
Se ℓ₄=0, l'ultima dà ℓ₁=ℓ₃=0 ⇒ tutto zero. Dunque si può eliminare l'ultima uscita. Le prime quattro danno la matrice su x,y,z,t:
```
r    0    C   r-C
0    r    0   r+A
p    0    q   0
0    p    0   q
```
Il determinante è a segno `(r q−p C)(r q−p(r+A))), nonzero come polinomio (la componente r q non può essere annullata dai termini divisibili per p). Quindi in rank4 la matrice è satura e ogni iperpiano fattore deve avere kernel sinistro e destro comune.

- Se ℓ₁≠0, A=0, il determinante ha fattore r. Ma su r=0 le sole due righe in fondo, coi coefficienti indipendenti p,q, non lasciano alcun kernel destro comune (minore costante C676).
- Se ℓ₁=0, ℓ₀=ℓ₄≠0, quindi C è multiplo di q e il determinante ha fattore q. Ma su q=0 le prime due colonne hanno coefficienti indipendenti r,p sulle quattro righe, quindi non lasciano alcun kernel sinistro comune (minore costante C676).

Entrambe le possibilità contraddicono rank4. È quindi escluso il rank9 iniziale; i dieci addendi originali danno l'upper bound 10. C676 rigioca le matrici, il blocco D, i tre addendi fissati e i due minori ±1.
