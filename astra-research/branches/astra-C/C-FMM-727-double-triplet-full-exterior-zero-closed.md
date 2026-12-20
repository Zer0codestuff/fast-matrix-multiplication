# C727 · Esclusa un'ala raw interamente zero, senza ipotesi sulla sua dimensione d'immagine

Contesto p7 F2 split doppia tripla sul grande P e cubo puro Q, come C636. Supponi che le sei forme raw annullino **tutta X** (non solo un asse). Scrivo V=R+X, tre ordinarie P `a_i,b_i,g_i`, e `A_X` la mappa x→(a_i(x)) in C³. Sia `B_Y` la mappa C³→Y* con colonne b_i|Y. Per la slice P, `B_Y A_X=I_X` perché H_P(X,Y)=0 e β_P(X,Y) è l'accoppiamento fisico. In particolare `A_X` ha rango2.

Come in C695, `b_i|X=0` e `Σ a_i(x)b_i|V=0` per tutti x: entrambe sono conseguenze dei due blocchi nulli S_P(V,X) e S_P(X,V) e dell'indipendenza delle a_i|V. Quindi `span(b_i|V)` ha rango≤1. Scrivo `b_i|V=d_i b` se nonzero. Se fosse zero, la traccia `T(r,x,y)=y r x` imporrebbe che tutte le matrici r∈sl₂ siano nello span delle tre dyadi `(b_i|Y)(a_i|X)`, che contiene anche I dalla slice P. Lo span dovrebbe avere dim≥4, impossibile.

Ora d=(d₁,d₂,d₃)≠0 e im A_X=ker d^t. Per ogni x∈X, z,z'∈V, T(x,z,z')=0. In coordinate ordinarie come (★) C695 resta

```
b ⊗ Σ a_i(x)d_i g_i|V  + [Σ g_i(x)d_i a_i] ⊗ b = 0.
```

Perciò per ogni r∈R con b(r)=0, la valutazione nella seconda gamba dà `Σ a_i(x)d_i g_i(r)=0` per tutti x: il vettore `(d_i g_i(r))_i` è multiplo di d, cioè g_i(r) hanno un valore comune tra gli i con d_i≠0. Per questi r l'ordine `T(r,x,y)` ha solo il contributo `Σ a_i(x)b_i(y)g_i(r)` (l'altro addendo è multiplo di b(r)). Su `R∩ker b` lo spazio fisico delle matrici r ha dimensione almeno2 ed è traceless. Ma le sue matrici devono appartenere al seguente span, che contiene I e ha dimensione al più2:

- Tre d_i nonzero: tutti i g_i(r) coincidono, span del solo I.
- Due d_i nonzero: i due termini raggruppati hanno un unico centro, quindi span della loro somma e della terza dyade, con somma I.
- Un d_i nonzero: il medesimo a_i|X è zero (im A_X=ker d^t), quindi span delle altre due dyadi, con somma I.

In tutti i casi l'intersezione con traceless ha dimensione ≤1 perché tr(I)=2≠0, assurdo. Il duale dà l'ala Y. In un ramo con asse spento rimangono pertanto soltanto **restrizioni esterne di rank 1**; C726 ha già chiuso quando l'immagine raw di R+X è 4D. Nessun risultato globale su rank22.
