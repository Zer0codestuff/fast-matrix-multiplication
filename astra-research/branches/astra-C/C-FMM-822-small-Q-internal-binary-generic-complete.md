# C822 · Completa la binaria+cubo su Q piccolo, anche interna accoppiata generica

C790,C792,C796,C800,C809,C810,C812,C815 coprono i casi particolari. Nel residuo C819, A,N,p,B,ξ,Z,U,V sono nonzero. Le due ordinarie Q hanno necessariamente lo stesso autovalore relativo alla slice Q, quindi `S=χ+ψ=(G+B−5κ−Z)/(cd p N)`. Pongo C₀=χψ=1/(cdp). La cubica fissa κ=A_c/D_c (equazioni C819), con A_c,D_c nonzero. Dopo sostituzione si lavora nelle **due sole coordinate** r₁₁,N e nel campo esatto Q(√−3), α=−1/2+√−3/6. Si provano entrambi i segni D=±√−3/2, entrambi rot,entrambi sign: otto carte finite.

## Generazione delle equazioni verificate
Il codice `fmm_binary_affine_generic_Q_scalar_interp_cert.py` costruisce con denominatori fattorizzati soltanto fra quantità provatamente nonzero:
1. il margine B (coppia Z₁, r_u+ξy) di C811;
2. il margine L₂,W₂: sostituisci dalla norma `N₀=(1−1/ξ)UV−(3α+1)N/Z`. Il residuo diviene lineare in S, e si usa il valore forzato dal Q-spectrum;
3. i due margini misti e il margine della norma, ciascuno lineare in χ dopo `ψ=S−χ, χ²=Sχ−C₀, ψ²=Sψ−C₀`. Se le tre equazioni sono J_iχ+K_i=0, allora `lin12=J₁ K₂−J₂ K₁=0` e `lin13=J₁ K₃−J₃ K₁=0`, senza dividere nei coefficienti lineari.

In replay `--small` basta il sistema dei **quattro numeratori** Bmargin, SumFromQ, lin12, lin13; il cubico è identicamente zero dopo eliminare κ. La formula L₂/W₂ è il prodotto ordinato delle tre matrici 3×3 meno entrambi i raw (non una simmetrizzazione), semplificato via C811. I termini raw e fisico del doppio margine sono stati anche ricontrollati separatamente contro il prodotto diretto.

## Elimination/replay esatto
Prendi i risultanti con il margine B rispetto a N. I risultanti sono polinomi in r₁₁: si ricostruiscono esattamente sul campo quadratico da valutazioni integre della matrice Sylvester e dal bound sul grado, scegliendo solo punti dove non calano i gradi in N e verificando un ulteriore punto. I gcd dei risultanti hanno soltanto fattori lineari nel campo quadratico:
- rot0,sign+: due fattori, molteplicità 7 ciascuno;
- rot0,sign−: un fattore, molteplicità 13;
- rot1,sign+: due fattori, molteplicità 7 ciascuno;
- rot1,sign−: due fattori, molteplicità 4 e 13.

In ogni valore di r₁₁ candidato, i numeratori in N hanno gcd di grado 4, oppure uno di grado 2 e uno 4 in (rot1,sign−). Eliminando solo radici che annullano quantità già provatamente nonzero, ciascuno scende a grado **0** nei due segni D. Il replay controlla separatamente i denominatori A_c,D_c,W_c,Z,N,ξ,B e le due forme r₁₂/r₂₁. Non saturare sulla coefficiente del margine L₂/W₂: può annullarsi e qui non è stata divisa. Non si usa alcuna prova modulare per questa conclusione.

Replay per rot=0,1, sign=−1,+1, sd=−1,+1:
`env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 ../../../.local/env/bin/python fmm_binary_affine_generic_Q_scalar_interp_cert.py ROT SIGN SD 0 --exact --small`.
Log separati `C-FMM-822-generic-small-exact-*.log`, tutti otto completati e tutti i 14 fattori condizionati di grado residuo zero.

**Portata:** chiusa tutta la ripetizione **eccezione+cubo sul piccolo Q** (binaria e tripla, esterna e interna) sotto p7 F2 split h_out=1 all-active, sette wedge genuine. Non è un lower bound rank22 globale. Inoltre non farne ancora una chiusura dell'intera firma senza controllare la tassonomia separata di **una tripla e una binaria sullo stesso nodo** con cubo sull'altro: gli attuali C636–C764 di doppia eccezione trattano due triplette.
