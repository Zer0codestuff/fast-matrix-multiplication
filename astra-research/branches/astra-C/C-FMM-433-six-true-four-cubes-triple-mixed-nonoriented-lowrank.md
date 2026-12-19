# C433 · Nodo misto, z non orientato: esclusione rank H₁≤2

Nel residuo C432 z è fuori da O₂ e I₂. Entrambi i kernel K,L lo annullano; siano r∈O₁, s∈I₁ i loro generatori, con L₀=β₁(r,·)∈I₁ e M₀=β₁(·,s)∈O₁. Rank H₁≤2 implica W=U dim2; W contiene M₀,L₀ dalle equazioni sui kernel, dunque li ha per base. Il pivot c₀=β₁(r,s) non è zero: altrimenti M₀,L₀ annullerebbero r, e H₁(r,·)=L₀≠0 sarebbe impossibile. Come C429 le due valutazioni su r,s danno `H₁=M₀⊗L₀/c₀+h L₀⊗M₀`. La parte rank1 B=β₁−M₀⊗L₀/c₀ ha forma l'⊗r' in O₁×I₁, con gambe che annullano r,s, rispettivamente. Quindi S₁=B−h L₀⊗M₀. La quinta coppia, quando è libera rispetto a S₂,β₃, deve apparire in S₁ (è ordinaria nonzero).

## Caso h=0

S₁=B ha rango1. Se non c'è condivisione fra S₂,β₃, le loro 5 coppie coprono tutto, e B non può appartenere a β₃ perché l'∈O₁, non O₃. Allora l'∈O₂+⟨z⟩ e r'∈I₂+⟨z⟩ impongono z∈(O₁+O₂)∩(I₁+I₂)=⟨a,b⟩ con entrambe componenti nonzero (C431: a,b,c,d,e,f=12,21,13,31,23,32). I kernel sono dunque r=E13,s=E31 a scala; W=⟨c,d⟩, B=a⊗b. Sul ciclo corretto a,e,d la tripla con suo cubo in W e z³ muoiono. Le coppie di S₂ hanno riga ⟨a,b,e⟩, colonna ⟨a,b,f⟩, nessuna coppia consecutiva sul ciclo; quelle di β₃ sono invertite. Contraddizione.

Se c'è condivisione, z è esterno ⟨e,f⟩, la quinta coppia è B. Sul ciclo corretto a,e,d non dà contributo (O₁×I₁ non è consecutivo). Nelle coppie di S₂, i supporti riga ⟨b,e,f⟩ e colonna ⟨a,e,f⟩ non danno nessuna coppia consecutiva; β₃ invertita. W in stella 1 e z esterno non vedono il ciclo intero, contraddizione.

## Caso h≠0

Le due dimostrazioni di C429 («gruppi disgiunti 3+2» e «gruppi con una condivisione») dipendono solo dalla forma appena ottenuta per S₁, da W=⟨M₀,L₀⟩ e dai supporti suturati (non dal tipo della cubica entro W). Si possono applicare con il cubo traceless mancante, cioè ponendo a zero il suo covettore nella conclusione di ognuna. In dettaglio, senza condivisione le due coppie di S₁ non possono provenire entrambe da uno dei due gruppi; la riusata da β₃ forza W=⟨c,d⟩ e rimanente a⊗b, poi z interno. I due incroci sulle slice E12/E21 nel blocco X×Y mancano interamente. Con condivisione, il riuso della coppia interna b⊗a di S₂ forza W interno ⟨a,b⟩, e allora gli stessi incroci mancano (le restanti coppie di S₂ sono esterne). Il riuso di d⊗c di β₃ forza W=⟨c,d⟩, con R=a⊗b; la slice E23 proiettata con righe modulo a e colonne modulo b sulla stella 1 non può dare d⊗a. Nessun cubo traceless supplementare è disponibile per colmare questi difetti. Registro C429 per i dettagli e le normalizzazioni.

Restano solo i casi non orientati con rank H₁=3, supporto W comune dim3. I sottocasi con e senza condivisione sono entrambi ancora aperti qui.
