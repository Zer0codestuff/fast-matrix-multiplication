# C395 · p6+4 binaria, ripetizione su altro nodo: rank≤2 della prima slice ordinaria nel tipo (z
otin O₂∪I₂)

Usa C385. Se z è fuori da O₂ e I₂, nei kernel sinistro/destro K,L si ha z(r)=z(s)=0 (altrimenti la slice 2 impone z nei rispettivi supporti). Quindi r∈O₁, s∈I₁ come vettori, e (L_1=β₁(r,·)in I₁), (M_1=β₁(·,s)in O₁), entrambi nonzero. H₁ ha le stesse valutazioni; (S₁=β₁-H₁) le annulla.

**Conclusione:** rank (S₁≤2). Infatti lo span dei supporti sinistri di β₁ e H₁ ha dimensione≤3 (O₁ dim2, H₁ rank≤2 e contiene M₁). La restrizione di r a questo span è nonzero (O₁ contiene la sua support form); imponendo l'annullamento si scende a dim≤2. Dualmente sul destro. Di conseguenza S₁ usa al più due coppie ordinarie nella decomposizione diagonale comune (C385).

Se S₂ e β₃ non condividono coppie, si dividono 3+2 i cinque slot, con supporti (L_2=O₂+⟨z⟩), (R_2=I₂+⟨z⟩), (L_3=O₃,R_3=I₃). I supporti comuni complessivi hanno dimensione5, così z ha componenti nonzero sia in O₁ che I₁. Queste componenti sono precisamente le due rette (O₁'=operatorname{ann}(r)cap O₁) e (I₁'=operatorname{ann}(s)cap I₁).

- Se (c=β₁(r,s)
e0), elimina il pivot comune (M_1⊗L_1/c) da β₁ e H₁. Ottieni (S₁=R_\beta-R_H), differenza di due matrici di rango≤1. La prima è nonzero e ha supporti (O₁',I₁'); la seconda si annulla a r/s nei lati rispettivi.
- Se c=0, H₁ deve avere rango2 (due valutazioni nonzero di un rank1 danno valutazione incrociata nonzero). Se w è indipendente da M₁ e da L₁, i supporti di H₁ sono (⟨M₁,w⟩) e (⟨L₁,w⟩). Ne segue w(r)w(s)≠0. Prendendo (A∈O₁,A(r)=1) e (B∈I₁,B(s)=1), i supporti di S₁ sono contenuti in (⟨M₁,A-w/w(r)⟩) e (⟨L₁,B-w/w(s)⟩). Se w∥M₁ o w∥L₁ serve un sottocaso separato.

Queste condizioni rendono la ricerca un confronto fra al più due coppie dal blocco 3+2; non sono da sole una contraddizione. Il ramo z∈O₂ o I₂ ha pareggi diversi e non è trattato qui.
