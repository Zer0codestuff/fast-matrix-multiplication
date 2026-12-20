# C695 · Un asse esterno spento può esistere solo perdendo rango sul kernel ordinario

Contesto p7 F2 split, doppia tripla sul nodo grande P e cubo puro Q. Non assumo h_out=0, o forma Fermat dei kernel. Scrivo V=R+X, R=sl₂, e a_i,b_i,g_i (i=1,2,3) le 3 orbite ordinarie P-only con g_i(P)=1. In C636 le a_i|V sono indipendenti (kernel comune K dim2); le due ordinarie del nodo Q hanno sinistra pura in Y e destra pura in X.

**Certificato:** se esiste x₀≠0 in X che annulla tutte e sei le forme raw delle due triple, allora le tre b_i|K hanno rango **al più 1**. Le orbite Q e gli aggiornamenti non cambiano questa implicazione. Dualmente vale per Y e L. In particolare il risultato esclude un asse spento in tutte le carte h_out=1 nelle quali il pairing skew dell'aggiornamento H_P tra K e V ha rango2.

Infatti, dai due blocchi S_P(V,x₀)=S_P(x₀,V)=0, essendo S_P=β_P−H_P, segue b_i(x₀)=0 per tutti i e `Σ α_i b_i|V=0`, con α_i=a_i(x₀). Il blocco S_P(x₀,Y)=y x₀ dà α≠0. D'ora in poi restringo le forme a V se non indico altro, e scrivo γ_i=g_i(x₀). Dalla traccia fisica nulla su (x₀,z,z') con z,z'∈V segue

`Σ α_i b_i ⊗ g_i + Σ γ_i a_i ⊗ b_i = 0`. (★)

Supponi rank delle b_i su K eguale a 2. Allora B=span(b_i) è 2D (c'è la relazione α), e B∩A=0 dove A=span(a_i)=ann(K).

- Se α ha supporto uno, il b_i relativo è zero su V, e (★) forza γ_j b_j=0 per ogni j per indipendenza delle a_j. In particolare, questo caso funziona persino senza l'ipotesi sui b|K.
- Se α ha supporto due, i b_i in quella coppia sono entrambi proporzionali e nonnulli (altrimenti rank B≤1). La relazione riduce il primo addendo a una dyade b_i⊗(g_i−g_j), a scala. Il primo addendo ha prima gamba in B, il secondo in A; essendo B∩A=0, ambedue scompaiono. Ne segue g_i=g_j su V e γ_k b_k=0 per ogni k.
- Se α ha supporto tre, il medesimo argomento separa interamente i due addendi. L'unica relazione fra i b_i è α; per ogni valutazione di z' in (★), i tre g_i(z') devono coincidere. Di nuovo γ_k b_k=0 per ogni k.

In tutti i casi, per r∈R e y∈Y resta in T(r,x₀,y) soltanto `Σ α_i b_i(y)g_i(r)`: l'altro termine usa γ_i b_i(r), e una rotazione usa b_i(x₀)=0. Per gli i con α_i≠0 le forme g_i|R concordano, dunque T(r,x₀,y) è `g(r)·S_P(x₀,y)=g(r)·y x₀`. Ciò impone r x₀∈C x₀ per ogni sl₂, impossibile.

La relazione b|K ↔ skew è esatta: su V×K la parte fisica β_P è simmetrica (non contiene Y); da H_P(k,z)=β_P(k,z) per k∈K, z∈V, segue S_P(z,k)=H_P(k,z)−H_P(z,k). Le tre sinistre sono indipendenti, perciò il rango di questo pairing è esattamente il rango delle b_i|K.

**Affinamento:** anche se B|K perde rango, il supporto 1 di α è sempre escluso come sopra; per supporto 3 e dim B=2, (★) proiettata modulo B nella seconda gamba forza g_i≡g_j (mod B) per tutti; segue γ_i=γ comune perché B annulla x₀. Se γ=0 si ha ancora l'invarianza; altrimenti proiettando la prima gamba modulo B si ottiene A∩B di dimensione 2 (la mappa Σa_i⊗b_i ha rank2). Quindi in supporto 3, dim B=2, l'unico residuo è b_i|K=0 tutti. Nessuna conclusione per rank B≤1 o per la carta non singolare; nessuna affermazione globale sul rank22.
