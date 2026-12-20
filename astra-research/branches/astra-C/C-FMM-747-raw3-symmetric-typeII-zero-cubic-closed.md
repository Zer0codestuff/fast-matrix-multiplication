# C747 · Chiusura integrale della Type II simmetrica raw 3D

Resta il caso F raw identicamente zero dopo C746. Supponi same Type II simmetrica e im raw(V)=3. H è simmetrico e U è un isotropo massimo. Se i due prodotti delle triple sono zero entrambi, U3 dovrebbe essere il sottospazio pesato delle quattro forme superstiti con due raw identicamente zero. In quel sottospazio di dim3 la skew ha rango2 (C641, o somma di due blocchi simplettici nondegeneri ristretta all'iperpiano). Impossibile. Se i due prodotti sono nonnulli, la fattorizzazione e dim U3 fanno valere Γ₁=Γ₂=1 e `g=−perm f`; per Ω=0 la permutazione è dispari. Nelle tre coordinate f, **H=(J−I)/3** ha det 2/27 e l'alternante raw Ω_H ha valore ±2/3. In particolare il rapporto **alternante²/determinante** di coppia (H,Ω_H) sul suo supporto è **6**. Per la vera coppia (G,Ω_G) su sl₂ il rapporto è **−2**.

La cubica ordinaria è identicamente zero. Se i tre quadrati `a_i b_i` fossero indipendenti, g_i∈A e la somma delle due 3-forme con supporti A e U* che si toccano in dim1 non potrebbe essere la 3-forma vera decomponibile, come C731. Per il calcolo Q_i di C729 (identico qui perché S è simmetrico e la raw cubic è 0), la dipendenza forza la matita **off-diagonale pura** S=q sym(u,v), `u=a₁−a₂,v=a₃` indipendenti. La relazione cubica forza `g₁+g₃=k a₂`, `g₂+g₃=k a₁`; il wedge ordinario è decomponibile, e se nonzero il suo supporto **contiene span(u,v)=supporto S**. È nonzero perché i supporti della vera e della raw differiscono: U* annulla d₀ con componente interna r₀≠0, mentre R* non lo annulla.

## Lemma del rapporto Gram/alternante invariato sotto la differenza di rango due

Fattorizza V per la retta x₀, comune radicale delle due metriche e delle due 3-forme. Si è in dim4. I supporti 3D delle due coppie, U* e R*, sono distinti; intersezione P0=span(p₁,p₂) dim2. Completa con x solo raw e y solo fisico, così che

```
Ω_H=α p₁∧p₂∧x,     Ω_G=δ p₁∧p₂∧y,       αδ≠0.
```

Il supporto della loro differenza è P3=span(p₁,p₂,δy−αx). Siccome supp S⊂P3, il vettore z con coordinate `(p₁,p₂,x,y)=(0,0,δ,α)` annulla S, dunque G(z,·)=H(z,·). Scrivi le matrici nondegeneri sui rispettivi supporti 3D come

```
H0 h      G0 g
hᵗ hₓ     gᵗ gᵧ
```

con H0,G0 simmetriche 2×2. L'uguaglianza in z rende hₓ=gᵧ=0 e δ h=α g: le parti lungo x e y sono indipendenti e quindi nulle. Poiché rank S=2 e i due vettori off-diagonali sono proporzionali h≠0, il blocco comune D=G0−H0 ha D(v,v)=0 sulla retta v∈ker hᵗ: infatti S(v,0,0) appartiene all'immagine S e al P0, e l'intersezione dell'immagine S con P0 è esattamente C h (una colonna in P0 è h, e un'altra deve avere parte fuori P0 per i blocchi off-diagonali). Così `hᵗ adj(G0) h = hᵗ adj(H0) h` (in 2D vale il valore sul vettore perpendicolare v=(-h₂,h₁)). I determinanti delle due metriche 3D sono dunque in rapporto `(δ/α)²`, usando il solito determinante bordato con angolo zero; entrambi nonzero. Ma lo stesso rapporto è quello dei quadrati delle due 3-forme. Pertanto **alternante²/determinante** è identico per le due coppie.

Applicato qui dà 6=−2, assurdo. Quindi **anche F=0 è impossibile**. Con C746 questo chiude tutta Type II **simmetrica** nella carta singolare raw 3D. Con C726, C744, C728–C732, quando c'è un asse raw spento rimane solo la Type II **skew nonzero** raw 3D, con F raw nonzero fattorizzato C733. Tutto sopra C. Non si conclude sulle ali entrambe iniettive o sul rango22 generale.
