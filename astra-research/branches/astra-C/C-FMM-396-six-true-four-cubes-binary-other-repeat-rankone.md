# C396 · p6+4, ultimo ramo binario: rank H₁=1 impossibile

In C385, ripetizione del nodo 2 distinto dall'eccezione su 1, con H₁=v⊗w+w⊗u+w⊗w e H₂=κ z². Assumi rank H₁=1. I cinque prodotti ordinari sono indipendenti in entrambe le gambe.

Per generatori r,s dei kernel comuni K,L, β₁(r,·) e β₁(·,s) sono entrambi nonzero. Se z è fuori da O₂,I₂, è perché r∈O₁, s∈I₁ (C395); anche se z∈O₂, per dualità K è uscente da 1 e s nonzero è nel blocco R+Y sugli archi 12,21,31,32. Se la slice 1 in s fosse nulla, s₂₁=s₃₁=0, quindi z(s)=0, e dalla slice 2 anche s₁₂=s₃₂=0: impossibile. Vale il duale per z∈I₂.

Perciò H₁, di rango1, ha riga O₁ e colonna I₁, dato che coincide con β₁ sui due kernel. La differenza S₁=β₁−H₁ ha rango1, perché nella matita locale 2×2 si annulla almeno su r e s e non può essere zero. Inoltre (u∥w) o (v∥w); nel primo caso w∈I₁ e v∈O₁+⟨w⟩, nel secondo duale. L'intero contributo nonordinario del nodo 1 su D è dunque sostenuto nella stella 1. Non vede un 3-ciclo di traccia corretto.

## Se z∈O₂ oppure z∈I₂
Considera z∈O₂ per dualità. S₂ usa due coppie, con riga O₂ e colonna (I₂+⟨z⟩), e β₃ usa due coppie O₃×I₃. Sono tutte disgiunte dall'unica coppia di S₁ (righe O₁, O₂, O₃ disgiunte). Un arco uscente da 2 è seguito, in un 3-ciclo corretto, dall'arco che unisce gli altri due vertici, né uscente né entrante a 2. Quindi le coppie di S₂ non contribuiscono, e quelle di S₁ e β₃ sono invertite rispetto al verso del ciclo. Il contributo del nodo 2 su D³ è (τ z³), sostenuto su O₂: pure nullo. Contraddizione.

## Se z è fuori da O₂,I₂ e S₂ non condivide con β₃
Usa C395. Le coppie si dividono 3+2, S₂ con supporti (O₂+⟨z⟩, I₂+⟨z⟩), β₃ con O₃,I₃. I due supporti di S₁ sono precisamente le proiezioni di z su O₁/I₁ (r/s annullano z e S₁ è la rimanente rank1 su O₁×I₁). La coppia di S₁ non può appartenere a β₃, quindi deve stare fra le tre di S₂. Con le proiezioni pure O₁,I₁ nonzero, ciò impone (z∈(O₁+O₂)cap(I₁+I₂)), ossia (z∈langle12,21angle) con entrambe le componenti nonzero.

La coppia condivisa S₁/S₂ è allora 12⊗21 (a scala). Le altre due di S₂ hanno le gambe nel residuo di rango2 dopo sottrazione; in particolare la loro parte noninterna sinistra è soltanto 23 e la destra soltanto 32, perché già S₂ aveva questi supporti. Sul ciclo 12,23,31, nessuna di queste coppie è consecutiva nel verso giusto: 12→23 non ha la colonna, 23→31 non ha la colonna, 31→12 non ha la riga. La condivisa è interna e β₃ è orientata al contrario. I nonordinari muoiono, sia il nodo1 (stella 1) sia il nodo2 (z interno). Contraddizione.

## Se z è fuori da O₂,I₂ e S₂ condivide con β₃
C385 dà (z∈langle23,32angle) con entrambe le componenti nonzero. La coppia condivisa S₂/β₃ è necessariamente 32⊗23, per i supporti. L'altra di β₃ deve quindi essere 31⊗13 (l'unica sottrazione che ne lascia rango1). S₁ ha riga O₁, che non incontra i supporti sinistri di S₂ e β₃, quindi usa l'unico termine rimasto. Sul ciclo 12,23,31: la coppia condivisa richiede 32, l'altra di β₃ richiede 13, S₁ è orientata al contrario. Qualunque coppia dei due termini rimanenti di S₂ ha riga in (langle21,23,32angle) e colonna in (langle12,23,32angle), prima e dopo la sottrazione: 12→23 manca la riga, 23→31 la colonna, 31→12 la riga. I due contributi nonordinari ignorano almeno un arco del ciclo (stella1 o piano 23/32). Contraddizione.

Dunque l'ultimo ramo di p6+4 binario richiede **rank H₁=2**, con u,v entrambi indipendenti da w. C395 forza in aggiunta rank S₁≤2 quando z è fuori da O₂/I₂; con z∈O₂/I₂ l'analogo rank≤2 segue dalla stessa prova poiché le due valutazioni di β₁ restano nonzero e i kernel annullano la slice ordinaria. Il caso rank H₁=2 non è risolto qui.
