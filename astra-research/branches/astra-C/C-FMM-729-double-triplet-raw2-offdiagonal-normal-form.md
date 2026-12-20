# C729 · Ala raw 2D: riduzione alla sola matita ordinaria fuori diagonale

Contesto residuo C728: x₀ raw spento, rank raw(X)=1, `d=dim im raw(V)=2`, dim B=2. Scrivo A=span(a_i|V), B=span(b_i|V), α_i=a_i(x₀). La mappa raw di K è iniettiva (C636) e ha immagine **tutta** U. La cubica raw su K è zero, quindi su U è identicamente zero; il pairing skew è zero su K e dunque su U. Ogni tensore ciclico di ordine tre su un piano è simmetrico (la differenza di due ordini è un 3-forma, nulla sul piano), perciò l'intero trilineare raw su V³ è zero. La parte ordinaria rende la vera alternanza sl₂ su V³, e la slice ordinaria S(V,V)=G−H è simmetrica di rango2. Poiché a_i|V sono indipendenti, supporto destro B e sinistro di S coincidono, e **B⊂A**. Rappresento b_i con le righe della matrice simmetrica rank2 M nella base a_i, dunque `Mα=0`. Scrivo Q_i=a_i b_i come quadrati.

La cubica ordinaria è identicamente zero su V, cioè `Σ Q_i g_i=0`. Se i tre Q_i fossero linearmente indipendenti, proiettare ciascun g_i modulo A nelle equazioni del cubico darebbe g_i∈A. (Basta la componente di bidegree 2+1 per una scissione dei generatori A⊂V*.) Allora il vero alternante avrebbe supporto contenuto in A di dimensione3. Ma il vero supporto è R*, di dim3, che annulla x₀ mentre A no. Impossibile. Dunque deve esistere una relazione nonzero sui Q_i, cioè un z=(z_i) con `z_i M_ii=0` e `(z_i+z_j)M_ij=0`.

Se α ha supporto tre, una componente isolata nel grafo degli offdiagonali ha anche diagonale zero (Mα=0), e la parte restante 2×2 ha rango≤1, vietato. Quindi quel grafo è connesso. La relazione sui Q_i impone allora che tutti z_i≠0, tutte le diagonali zero e il grafo bipartito (un ciclo dispari cambierebbe il segno di z_i). Su tre vertici resta un cammino, ma una riga di foglia di Mα sarebbe M_ij α_j≠0. Dunque **supporto tre impossibile**.

Per supporto due, rinomina e scala i primi due fattori (a_i e b_i reciprocamente) per avere α=(1,1,0). Risulta

```
M = [[p,−p,q], [−p,p,−q], [q,−q,r]],  pr−q²≠0.
```

Q₁,Q₂ sono indipendenti. La relazione restante richiede che `a₃ b₃` sia un multiplo di b₁, che non è proporzionale a b₃ (rank2); per fattorizzazione, `b₁∥a₃`, cioè p=0,q≠0. Inoltre b₃ deve appartenere allo span a₁,a₂ per appartenere allo span dei due quadrati divisi per b₁, quindi r=0. Resta esattamente il punto **p=r=0, q≠0** (matita simmetrica pura fuori diagonale sul piano a₁−a₂,a₃).

In questa carta, il cubico identicamente zero impone `g₁+g₃=k a₂` e `g₂+g₃=k a₁` per uno stesso k; segue dalla coprimalità di a₁,a₂ nel termine `a₁(g₁+g₃)−a₂(g₂+g₃)`. L'alternante ordinario è un wedge con i due fattori comuni a₁−a₂ e a₃, quindi questi due fattori devono essere fisicamente interni (nel supporto R* del vero alternante). Vuol dire che il piano S(V,V) non può usare neanche l'asse X visibile. Non si esclude ancora questa riga o l'immagine raw 3D.
