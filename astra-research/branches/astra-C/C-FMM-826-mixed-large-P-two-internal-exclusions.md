# C826 · Ripetizione tripla+binaria sul grande P: due carte interne escluse

Contesto C825. Il cubo Q singleton è puro, S_Q=β_Q, le cinque famiglie ordinarie sono indipendenti esattamente. Le due Q-active hanno supporti Y*,X* e le tre P-only sono P-attive.

## Raw interamente interno
Se u,w,v,f,g annullano X+Y, H_P è interno, e S_P=β_P−H_P ha supporti nelle direzioni fisiche R*+X*, R*+Y*. Ogni Q-active ha a pura Y e b pura X, dunque nessuna è P-attiva: in una slice con famiglie indipendenti ogni g_i(P) nonzero implica l'inclusione di entrambe le forme a_i,b_i nei rispettivi supporti. Restano tre P-only, con a_i(Y)=b_i(X)=0. Nel blocco T(z,x,y)=y z x per z∈P+R=Mat₂,x∈X,y∈Y, il raw è totalmente spento (anche il cubo Q) e delle P-only sopravvive esclusivamente a_i(x)b_i(y)g_i(z). Le Q-only non contribuiscono in alcuna rotazione: a_Q(x)=b_Q(y)=0 e a_Q(z)=b_Q(z)=0. Tre dyadi non possono coprire lo spazio fisico Mat₂ di dimensione quattro. Contraddizione.

## Inattivo v annulla entrambi i kernel K,L
Su K, il cubico e v=0 fanno w proporzionale a u. Il cono raw deve vedere almeno due direzioni per l'iniettività di β_P(k,·); in particolare u|K nonzero e sulla sua retta kernel k₀, v,u,w=0, f(k₀)≠0. Dunque β_P(k₀,·)=f(k₀)v, e v∈R*+Y*. Dualmente esiste l₀∈L con v,u,w=0, g(l₀)≠0, e v∈R*+X*. Perciò v puro interno e sia k₀ sia l₀ sono multipli del suo duale di traccia r_v, una retta comune K∩L. Siccome v(r_v)=0, r_v²=0 (traceless 2×2). In T(r_v,r_v,z), le ordinarie muoiono su K∩L, la tripla raw interamente cieca su r_v, e il cubo Q puro zero. Rimane il termine binario f(r_v)g(r_v)v(z) nonzero, assurdo perché r_v²=0.

Restano: raw con proiezione esterna e almeno uno tra v|K,v|L nonzero (C825 dà già una normale binaria sul piano in tal caso). Nessun lower bound globale.
