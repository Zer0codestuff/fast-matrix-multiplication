# C724 · Esclusa la carta Hessiana piatta; due ali spente vietate anche in W4 (raw unilaterali 4D)

Contesto della sola carta residua C714, due triple raw piene su E=CP+V/Cx₀; U=im raw(V) 4D. Nella carta di punto media z=e (λ=1), C714 lascia l'eccezione Hessiana piatta p,q sulle due rette Fourier opposte, `ab=cd=0`. **Questa eccezione è impossibile.**

Normalizza la base Fourier in modo che ν sia sul modo u nel primo blocco e sul modo v opposto nel secondo, entrambi nonzero. La relazione Fourier di U è allora `g_{+}=k f_{−}` con k≠0. Scrivi s=f_−, u=f_+, v=g_−, e m per la media f (la media g è −m). Sono quattro coordinate indipendenti. La cubica raw, perché Γ_f=Γ_g=1, è esattamente

```
F = u³ + v³ + (1+k³)s³ − 3 m s(u−k v).
```

La skew raw ha supporto `span(s,w)` con `w=u−k v` (i due blocchi contribuiscono du∧ds e k ds∧dv con lo stesso fattore); dunque a₃,b₃ generano precisamente quel piano e N=ker(s,w). La vera cubica su V è zero, quindi F è la somma (a segno e a scala) dei due pezzi `β²u₀` e `a₃ b₃ g₃`. Poiché z=e, β(e)=0 e β ha un coefficiente nonzero lungo v nelle coordinate (s,w,v,m), dalla proprietà β|N≠0. Confronta il coefficiente di m: il lato raw è −3 s w; nell'altra espressione appare `const·β² + const'·a₃b₃`. Il primo pezzo è l'unico con termine v², e il coefficiente di m in u₀ deve quindi essere zero. Ne segue `a₃b₃∝s w`. Restringendo ora a s=0 si otterrebbe `u³+v³ ∝ β(u,v,0)² u₀(u,v,0)`, impossibile perché `u³+v³` ha tre radici proiettive distinte e β|_{s=0} è una forma nonzero. Nessuna divisione per k³+1; vale anche su quella carta.

## Conseguenza comune a due ali

Riepilogo C713/C714/C724: in una singola ala singolare raw 4D sopravvivente, il punto z e la forma β sulla coordinata raw U sono determinati a scala dalla **sola cubica raw su U e dal suo piano radicale N**. Se λ=1, z=e e β è la riga Hessiana H_e(n,·) per n∈N\Ce, nonzero grazie all'esclusione sopra; se λ≠1, z è l'unico punto visibile C713 e β∥H_z(e,·). Cambiare l'ordine ciclico nella dimostrazione duale inverte il segno di Ω, ma non cambia N, il cubico F o questa retta Hessiana.

Supponi ora W=4, `im raw(V)=im raw(R+Y)=4`, e due assi X,Y raw spenti. Le due immagini raw sono lo **stesso** U=W*, pertanto le due forme di accoppiamento β e δ danno lo stesso covettore a scala su R. Entrambe sono le normali dei due Borel, quindi `y₀x₀=0`. Nella slice P, `Σ a_i(x₀)b_i(y₀)=0`; dato che i due supporti hanno cardinalità 2 in un insieme di 3, non possono intersecare in un unico posto (prodotto nonzero). Devono coincidere. Ma allora vale la stessa contraddizione C723, che sulla carta stesso supporto non usa W5: `c c'=−1` annulla sul R la combinazione duale delle b che dovrebbe essere la sua normale Borel nonzero. Quindi **due ali singolari impossibili anche in W4 purché entrambe le immagini unilaterali raw siano 4D**. Ancora liberi casi raw di dimensione inferiore, o una sola ala singolare.
