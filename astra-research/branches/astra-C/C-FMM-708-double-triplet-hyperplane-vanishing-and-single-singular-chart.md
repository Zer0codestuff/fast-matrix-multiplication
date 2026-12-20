# C708 · Doppia tripla P: una sola carta sopravvive per l'asse spento e immagine raw 4D

Contesto C636/C695/C696, p7 F2 split, doppia tripla sul grande P e cubo puro Q. La prima conclusione qui **non** assume un asse spento. Denoto U l'immagine raw di V=sl₂+X e A=span(a_i|V), B=span(b_i|V) per le tre ordinarie P-only. Se dim U=4, allora **dim B≥2**, anche con h_out=1.

## Lemma del sottospazio senza ordinarie

Se su un sottospazio S⊂V, per ciascuna ordinaria P almeno una delle gambe a_i,b_i muore, allora l'immagine raw di S ha dimensione ≤2. Infatti le ordinarie P si annullano su S³ e sulla slice P di S×S. Il nodo Q scompare già su V³ e sulla slice P. Dunque la cubica raw è zero, la bilineare H_P coincide col Gram fisico simmetrico e il trilineare raw coincide con la traccia fisica. Si possono ripetere **sull'immagine raw** gli argomenti C636. Se i due prodotti nulli, ciascun gruppo perde una forma, e i due bivettori residui si devono cancellare; la dimensione è ≤2. Se nonnulli, la fattorizzazione dà dim≤3; a dim3 le tre prime forme sono indipendenti, g=−perm f, Γ₁=Γ₂=1 e permutazione dispari. Il Gram nelle tre coordinate è nondegenere con determinante 2/27; scegli qualunque tre preimmagini, la loro proiezione fisica in sl₂ è un isomorfismo, e l'alternante ha quadrato −4/27, contro 4/9 raw. Non serve che tutto S inietti nelle coordinate raw.

Ora se dim B≤1, il sottospazio S=ann(B)∩V ha codimensione ≤1 in V, e ha immagine raw di dimensione ≥3, in contraddizione. Dualmente sull'altra ala.

## Asse x₀ raw spento, dim U=4

C695 impone α^t B=0, con `α_i=a_i(x₀)` non tutti zero. Quindi dim B=2 esattamente. C695/C696 escludono supporto uno e tre, rispettivamente. Rinomina i primi due indici come il supporto di α; allora `b₁=β,b₂=cβ` su V e `c=−α₁/α₂`, con b₃ indipendente da β. Se β|K≠0, (★) C695 valutata al primo ingresso su K impone g₁=g₂; come in C695 la traccia renderebbe invariante x₀. Dunque β∈A e β|K=0; C696 dice b₃|K≠0.

Con γ_i=g_i(x₀), (★) diventa

`α₁ β⊗(g₁−g₂) + (γ₁ a₁+c γ₂ a₂)⊗β + γ₃ a₃⊗b₃=0`.

Proiettando la prima gamba modulo Cβ, si ottiene `γ₁ a₁+cγ₂ a₂∈Cβ` e `γ₃ a₃∈Cβ` perché β,b₃ sono indipendenti. Ne segue `g₁−g₂∈B`, e valutando in x₀ (annullato da B) `γ₁=γ₂=γ`. Se tutti γ sono nulli, ancora g₁=g₂ e assurdo fisico. I due casi rimanenti sono disgiunti:

- γ₃≠0, γ=0, β∥a₃. Allora S=ker β⊂V è una **iperpiano senza ordinarie**: b₁,b₂ annullano S, e a₃ annulla S. La sua immagine raw ha dim≥3, impossibile dal lemma precedente.
- γ≠0, γ₃=0, `β∥a₁+c a₂`, e `g₁−g₂∥β` con proporzione nonzero. S=ker β lascia un unico contributo ordinario (la terza orbita), e resta aperto.

In particolare restano una specifica carta a due posti mescolati e le carte im raw(V)≤3, non l'intero profilo singolare. I due argomenti valgono sopra ℂ e la controparte su Y è duale. Nessuna rivendicazione di risultato globale.
