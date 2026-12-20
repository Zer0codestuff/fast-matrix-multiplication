# C732 · Ala raw piccola: chiusura Type I e riduzioni Type II

Contesto residuo C728/C729/C731, con `dim im raw(V)≤3`, rank raw(X)=1, dim B=2, α a supporto due. Normalizzo (a_i,b_i reciprocamente) `α=(1,1,0)`, quindi `b₁|V=β`, `b₂|V=−β`, b₃ indipendente. L'equazione (★) di C695, valutata su K, mostra come in C708 che β|K=0 (altrimenti g₁=g₂ e assurdo dell'asse invariante). Proiettando (★) modulo β nella prima gamba dà ancora esattamente i due tipi C708, senza usare raw(V)=4. Esiste d₀∈kernel raw(V) con r₀=proj_R(d₀)≠0: il kernel in V è almeno2D, ma la sua intersezione con X è una sola retta.

## Type I è impossibile

Qui `S|V×V=κβ⊗β+a₃⊗b₃`, κ≠0, e le due ordinarie accoppiate sono il cubico tangente C710. La stessa valutazione su (r,x₀,y) di C710 (indipendente dalla raw dim) mostra β|R normale al Borel fisico di x₀, dunque nonzero isotropa. Se a₃,b₃ sono proporzionali, la loro alternanza, come quella del paio tangente, è zero. La vera alternanza dovrebbe allora essere soltanto il wedge raw, impossibile: U* delle forme raw su V o ha dim≤2, oppure dim3 ma non può essere R* perché annulla d₀ e r₀≠0.

Se a₃,b₃ sono indipendenti, (S−Sᵗ)(d₀,·)=0 (la parte raw muore in d₀ e G è simmetrico) implica a₃(d₀)=b₃(d₀)=0. Dunque la riga S(d₀,·)=κβ(d₀)β deve coincidere con il funzionale fisico `tr(r₀r_·)` nonzero. Questo forza β proporzionale a quel covettore e β(d₀)≠0, cioè r₀ nonisotropo. Contraddice la normale isotropa di C710.

## Type II con skew nonzero: riduzione esatta al punto nilpotente

Qui `a₃=kβ`, `g₁−g₂=−γ₃k b₃` su V, `γ₁=γ₂=0`, `γ₃≠0`. Poni u=a₁−a₂. La slice è `S=u⊗β + kβ⊗b₃` e il suo skew è `(u−k b₃)∧β`. Supponi questo wedge nonzero. Valutando in d₀ la skew forza `β(d₀)=0`, `u(d₀)=k b₃(d₀)`; dalla riga fisica `u(d₀)β=tr(r₀r_·)≠0` si vede che β è **interna** e r₀ è isotropo. Inoltre Ω è nonzero su U e K è un piano isotropo; se dim U=2 K la saturerebbe e Ω sarebbe zero. Dunque dim U=3, il kernel raw di V è span(x₀,d₀), e **β∈U*** perché annulla entrambi. La sua iperpiana in U è l'immagine di K.

Il cubico ordinario è `β[u g₂ + k b₃(g₃−γ₃ a₁)]` e deve cancellare quello raw. **Il cubico raw non può essere identicamente zero**. Per vederlo, supponilo zero e classifica i due prodotti di tre lineari su U:

- Se entrambi zero, ogni tripla perde almeno una forma e i wedge raw sono nulli. Dopo rotazioni indipendenti, i raw sono (x,y,0),(z,w,0) con unica relazione pesata Γ₁(x+y)+Γ₂(z+w)=0, poiché U è 3D. H è `(Γ₁ x⊗y+Γ₂ z⊗w)/3`. I suoi kernel sinistro e destro in U sono rispettivamente x=z=0 e y=w=0, perché ciascuna coppia di forme è indipendente nel sottospazio pesato. Perciò H non ha **radicale comune**, benché la forma totale H abbia rango2.
- Se i due prodotti nonnulli, la fattorizzazione e dim U=3 obbligano Γ₁=Γ₂=1 e `g=−perm f`; skew nonzero obbliga perm pari. In quel caso i wedge raw si annullano, mentre H è due volte il blocco ciclico, invertibile e senza radicale comune.

In entrambi i casi il vero wedge deve quindi essere soltanto l'ordinario, con parte `u∧β∧g₂ + kβ∧ b₃∧(g₃−γ₃ a₁)`. Se u e b₃ sono indipendenti, dal cubico nullo segue `g₂=η b₃`, `k(g₃−γ₃ a₁)=−η u`, e anche il wedge ordinario è zero, impossibile. Se u∝b₃, lo wedge nonzero forza β e b₃ entrambe puramente interne su V, quindi H(V,X)=H(X,V)=0. Questo dà un radicale comune nonzero di H in U, perché rank raw(X)=1. Contraddizione.

**Stato affidabile:** la sola carta residua è Type II; se la slice ha skew, il suo raw(V) è 3D, con β raw interna, r₀ nilpotente nonzero, e un cubico raw **nonzero** con fattore β. Se la slice è simmetrica restano entrambe le dim 2/3 (dim2 vincolata a C729).
