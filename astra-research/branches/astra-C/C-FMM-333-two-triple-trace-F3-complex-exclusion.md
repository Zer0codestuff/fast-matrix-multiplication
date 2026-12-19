# C-FMM-333 · Sette wedge veri e attivi, esattamente due eccezioni: esclusione complessa quando dim F=3

**Teorema.** Nel ramo p7 con tutte e sette le orbite a wedge nonzero e tutte attive, esattamente due eccezioni a più di una traccia, al più un cubo e F di dimensione 3, non esiste formula su ℂ. C326 forza F split diagonale, eccezioni triple sui vertici 1,2 e l'unico cubo sul vertice 3. Usa convenzioni e indipendenza delle cinque coppie ordinarie di C332. Qui si chiude precisamente il residuo isotropo di C332.

## Due kernel isotropi
Siano r∈R+X, s∈R+Y i generatori dei kernel ordinari sinistro e destro. Conserva q_r=r₁₂r₂₁, q_s=s₁₂s₂₁, M_i=β_i(·,s), L_i=β_i(r,·), c_i=β_i(r,s). C332 esclude q_r q_s≠0. Supponi q_r=0, senza perdita per dualità. C328 e il lemma d₁|K iniettivo in C332 fanno sì che d₁(r),d₂(r) siano entrambi nonzero (e analogamente per s). Poiché i due d_i sono suriettivi e l'accoppiamento ciclico su V è nondegenere, L_i=H_i(r,·), M_i=H_i(·,s) sono tutti nonzero. Stanno in I_i,O_i disgiunti, e dunque le deviazioni d_i sono ancora esattamente supportate su span(M_i,L_i). Anche c_i≠0: se c_i=0, allora M_i(r)=L_i(r)=0 e quindi H_i(r,·)=0, impossibile. Restano valide le formule di C332 per c_i≠0:
- S_i=β_i−H_i ha rango2, con supporti sinistro span(M_i',L_i), e destro span(L_i',M_i−(q_s/c_i)L_i).
- M_i' è una forma nonzero di O_i che annulla r, L_i' analoga in I_i per s.

Se q_s≠0, il supporto destro è un grafico su I_i e non interseca X. Perciò β_Q non condivide coppie con S_i. Attingendo due coppie ciascuna da cinque, S₁ e S₂ condividono esattamente una coppia; il suo fattore destro sta in R. Dal grafico di C332, questo è impossibile se s_{3i}≠0 per uno dei due i, dato che q_s≠0. Quindi s_Y=0. Allora c_i=r_{ij}s_{ji}; entrambi nonzero impongono q_r≠0, contraddizione. **Necessariamente q_r=q_s=0.**

Ne segue
S_i = k_i M_i'⊗L_i' + h_i L_i⊗M_i,
con k_i,h_i nonzero, H_i sempre supportata su span(M_i,L_i), e le uniche linee possibili nei supporti sinistro/destro sono i piani O_i+I_i. Ci sono ancora sei occorrenze di coppie nelle tre slice su cinque coppie tutte attive. Classifichiamo la ripetizione unica.

## Caso A: S₁ e S₂ condividono una coppia
I due fattori condivisi sono interni in R. Il supporto sinistro span(M_i',L_i) può avere una retta interna solo se M_i' è interno (r_{ij}=0) o L_i è interno (r_{i3}=0); cannot combinare le componenti esterne, che vivono rispettivamente nelle distinte coordinate i3,3i. Non possono essere entrambi interni allo stesso vertice perché c_i=r_{ij}s_{ji}+r_{i3}s_{3i}≠0. Il duale destro dice che una retta interna è L_i' se s_{ji}=0, o M_i se s_{3i}=0.

Scambia 1 e 2 se serve per rendere il fattore sinistro comune la coordinata 12. Corrisponde a M₁' e L₂, dunque r₁₂=r₂₃=0, r₁₃,r₂₁≠0. Da c₂≠0 segue s₁₂≠0, dunque s₂₁=0 (q_s=0). Il solo fattore destro comune possibile è 21, da L₁' e M₂, perciò s₃₂=0 ed è s₃₁≠0.

La coppia condivisa è 12⊗21, esattamente la coppia M₁'⊗L₁' di S₁ e la coppia L₂⊗M₂ di S₂. In ciascuna slice il coefficiente che rimuove questa coppia è univoco perché l'altra gamba sinistra e l'altra destra sono indipendenti, e deve rimanere rango1. Le coppie non condivise sono allora 31⊗13 (S₁) e 23⊗32 (S₂), oltre alle due di Q con supporto Y×X. Queste coppie non permettono alcun ciclo orientato corretto: le coppie inverse al ciclo (uscente→entrante allo stesso vertice) si annullano, come 12⊗21 che richiede due archi interni. Le eccezioni hanno supporto solo nella stella del loro vertice, dunque mancano un arco ciascuna, e il cubo muore. Contraddice tr(E12 E23 E31)=1.

## Caso B: Q e S_i condividono una coppia
Scambia 1 e 2 per i=1. Poiché Q ha supporto Y×X, la coppia comune in S₁ deve essere L₁⊗M₁ con L₁ puramente in Y, M₁ interamente in X (M₁' si trova in O₁ e L₁' in I₁). Ciò dà r₁₂=s₂₁=0 e r₁₃,s₃₁≠0. Nelle basi degli archi, la coppia comune è 31⊗13. Esiste una sola rimozione scalare che lascia rango1 in ciascuna slice. Le altre coppie diventano 32⊗23 per Q e 12⊗21 per S₁. L'eccezione 1 è supportata interamente sui due archi 13,31.

Ora valuta il tensore con primo argomento f=E13 oppure E31, e restringi gli altri due argomenti alla stella del vertice 2, cioè W=span(E12,E32,E21,E23). Il cubo e le eccezioni si annullano (la prima non vede W, la seconda non vede f). Anche la coppia condivisa 31⊗13 si annulla, perché richiede due archi fuori W e c'è un solo f. Le due coppie ordinarie uniche di Q,S₁ danno multipli rispettivamente di 32⊗23 e 12⊗21: se f occupa una delle loro gambe traceless, il risultato è zero, quindi resta solo la forma centrale valutata in f.

Sia J_f il contributo delle due ordinarie che appaiono soltanto in S₂. Il loro supporto sinistro/destro è quello di S₂ e le loro gambe traceless si annullano in f. La vera traccia, nelle due slice ristrette, è rispettivamente 32⊗21 e 12⊗23. Quindi J_f deve stare in I₂⊗O₂, dopo avere sottratto le due possibili coppie 32⊗23 e 12⊗21. Il supporto sinistro di S₂ incontra I₂ precisamente in ⟨L₂⟩ e il destro incontra O₂ precisamente in ⟨M₂⟩; ne segue J_f∈⟨L₂⊗M₂⟩. Modulo lo span di 32⊗23 e 12⊗21, però, le due vere slice sono linearmente indipendenti. Una sola retta di J_f non può darne entrambe. Contraddizione.

I casi esauriscono le occorrenze. Il risultato non copre F2, m=6, un wedge nullo, o più di due eccezioni.
