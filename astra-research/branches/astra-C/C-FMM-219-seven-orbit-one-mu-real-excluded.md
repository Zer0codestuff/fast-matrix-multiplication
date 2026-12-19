# C-FMM-219 · Sul reale è escluso il sottocaso con una sola μ nonzero di C218
 
Nel ramo C217/C218 reale, due orbite ordinarie agiscono su Q e almeno una è Q-only. Assume per assurdo μ₁=0, μ₂≠0. Dopo una base sul blocco P si scrivono tali orbite (t₁,y₁,x₁) e (t₂,y₂,x₂), dove X_i=E_{i3}, Y_i=E_{3i} sono vettori e x_i,y_i le coordinate corrispondenti. Pongo A=β_P−μ₂ y₂⊗x₂ e M=A−H. A ha rango6, H rango2, M rango4. La caduta saturata dà i due supporti di H e di M contenuti in quelli di A, per inclusione e dimensioni; in particolare l'eccezione si annulla su X₁ e Y₁, e le quattro forme sinistre delle orbite P-only si annullano su Y₁.
 
Il sottospazio D'=R⊕span(X₁,X₂,Y₂) nel lato sinistro è un complemento alla retta ker(sin)A=span Y₁; a destra il complemento analogo omette X₁. Per la parte che serve qui si può prendere direttamente il 5D W=R⊕span(X₂,Y₂): la riga X₁ di A ha il coefficiente indipendente della colonna Y₁, e H si annulla su X₁ e Y₁. Quindi ogni vettore di ker(sin)M ha coordinata x₁=0, e
`ker(sin)M = span(Y₁) ⊕ K` con K⊂W, dim K=2.
 
La mappa delle valutazioni V:K→ℝ² data da u,v è un isomorfismo: se u(z)=v(z)=0, anche w(z)=0, quindi H(z,·)=0 e M(z,·)=0 imporrebbe A(z,·)=0. Ma A ha kernel sinistro nullo dentro W. Ne segue che u,v,w restano tre forme nonzero, a due a due indipendenti, su K.
 
Per z∈K, tr(z³)=3 x₂(z)y₂(z)R₂₂(z). Nella formula, le quattro orbite P-only si annullano a tre ingressi z, come il cubo; la prima orbita Q si annulla perché x₁=y₁=0. Resta esattamente
`x₂(z)y₂(z)[R₂₂(z)−t₂(z)] = γ u(z)v(z)w(z)`.
Il membro destro non è il polinomio nullo, in particolare x₂ non è identicamente zero su K.
 
Sostituisci ora z+sY₁ nella stessa valutazione cubica. Il vettore è ancora nel kernel comune delle quattro forme sinistre P-only. H, e in realtà tutte le forme eccezionali, si annullano su Y₁; la prima orbita Q continua a morire perché x₁=0. Dal coefficiente di s si ottiene
`x₂(z)[ R₁₂(z) − t₂(Y₁)y₂(z)] = 0` su K.
Integro ⇒ R₁₂(z)=t₂(Y₁)y₂(z) su K.
 
Il vettore r del kernel sinistro comune delle sei orbite di C217 è in R+X (dunque y₁=y₂=0), ed appartiene a ker(sin)M; per la riga X₁ indipendente appartiene a K. Pertanto R₁₂(r)=0: il suo blocco traceless R è triangolare reale e tr(r²)=tr(R²)=2R₁₁(r)²≥0. C217 impone invece tr(r²)<0 per r≠0. Contraddizione.
 
Su ℂ rimane un vincolo, non un'esclusione: r e s hanno blocco centrale triangolare in versi opposti e coordinate fuori diagonale X₂ e Y₂ nonzero (seguendo la stessa identità cubica sui due kernel: i tre fattori sono distinti, quindi non possono esserlo x₂,y₂ in proporzione). Sui reali resta il caso μ₁=μ₂=0 con il piano U confinato in esattamente uno dei due supporti della slice P. Nessuna pretesa per 7+1 fuori dalla firma assunta.
