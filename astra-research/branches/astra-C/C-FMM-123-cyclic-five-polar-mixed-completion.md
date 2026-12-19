# C-FMM-123 · Un eventuale rank22 ciclico a quattro orbite ha almeno sei poli 2-adici

**Risultato:** nel settore razionale 3×3 con 22 termini, ciclo esterno, quattro orbite di taglia3 e dieci cubi fissi, **ogni** eventuale formula ha almeno **sei tensori semplici 2-adicamente polari**. C114 elimina al più quattro, C120 elimina cinque cubi, qui si elimina l'ultimo caso di cinque poli: un'orbita e due cubi. Si rimane in questo settore e non si fa alcuna affermazione sul rango generale 22 né sulla fattibilità dei sei o più poli.

## Perché rimane soltanto un cluster comune

L'orbita polare ha ordine j; i cubi possono avere ordini k,l. Un cubo isolato al livello più profondo non può cancellarsi; neppure un'orbita isolata, perché la somma ciclica di tre tensori semplici primitivi è nonzero (C106). Se tutti sono allo stesso livello, l'orbita primitiva non può uguagliare due cubi (C116). Restano:

1. I due cubi sono entrambi più profondi dell'orbita. La prima riduzione della loro differenza è una W tangente o un cubo. L'orbita primitiva può avere due direzioni uguali e una distinta (caso W, escluso completamente in C121), o tre uguali nella direzione comune a quella dei due cubi. Non può essere indipendente dimensione3 (wedge), né tre direzioni binarie distinte di un piano (i suoi tre flattening nonzero in una direzione hanno tutti rango2, diversamente dal pattern W).
2. L'orbita e un cubo sono entrambi più profondi dell'altro cubo; chiama Δ>0 il dislivello. I primi quattro termini primitivi sono sulla stessa retta, perché una somma ciclica primitiva uguale a un cubo deve avere i tre fattori sulla stessa direzione (C106). Normalizza il pivot e scrivi l'orbita come d+α,d+β,d+γ rispetto al cubo profondo d. Per cancellazione fino a Δ, la somma α+β+γ è divisibile per 2^Δ; il coefficiente ordinato di grado2 ha valutazione esatta 2m (m è la minima valutazione di α e β, come in C110), perciò 2m≥Δ. Il termine di grado3 scompare modulo2 dopo dividere per 2^Δ, e tutti gli altri termini hanno almeno un fattore d modulo2. Per cancellare il cubo meno profondo, la sua direzione deve dunque essere la stessa d: proiettando tutti e tre i fattori al quoziente per d, quel cubo altrimenti sarebbe ancora nonzero.

Quindi in ogni caso ancora da eliminare le cinque direzioni primitive coincidono modulo2. Un solo pivot binario le normalizza tutte. Le due direzioni cubiche possono essere assunte distinte su Q: se fossero uguali, il loro contributo integrale alla slice centrale ridurrebbe a un multiplo di D⊗D, con D tracefree (è la direzione comune delle tre forme polari tracefree). L'identità diag(B)=B(I,·) annullerebbe questo multiplo e otto cubi regolari non basterebbero al rango9.

## Algebra locale di cinque valutazioni con azione ciclica

Lavoriamo su L=Z_(2). In L^5 prendi le tuple delle cinque valutazioni delle coordinate normalizzate. Genera l'algebra R con quelle tuple e le loro rotazioni σ nelle prime tre posizioni (σ fissa le due posizioni cubiche). Le tre direzioni dell'orbita sono indipendenti in Q per il wedge Cartan, e le due cubiche sono distinte; le tuple e le rotazioni separano tutti e cinque i punti (un punto cubico non può avere le stesse valutazioni di tutte e tre le rotazioni di un punto orbitale). Quindi R è libera di rango5. A=R/2R è locale con residuo F2 poiché tutti i generatori hanno costante lo stesso residuo nelle cinque posizioni, come in C114. Mediare sulle tre rotazioni è lecito (3 unità). Dunque A si decompone in invarianti A0 di dimensione3 e in M, rappresentazione irriducibile binaria di dimensione2 per C3 (la stessa ripartizione è immediata in Q^5 e si conserva con l'idempotente di media). Il gruppo M è nel massimale.

I radicali invarianti agiscono zero su M: il loro prodotto commuta con σ ed è nilpotente, e ogni endomorfismo nonzero di M che commuta con σ è invertibile. In caratteristica2, l'elevazione al quadrato è additiva ed equivarante; il suo tratto da M negli invarianti è zero, e il tratto da M in M non può essere invertibile per nilpotenza. Quindi x²=0 per ogni x∈M. La moltiplicazione su M è alternante (bilineare), il suo valore su una base è una κ invariabile (Λ²M è banale come rappresentazione) che annulla il massimale. L'algebra locale A0 di lunghezza3 è o a radicale quadrato zero oppure F2[n]/n³.

Il funzionale λ su R⊗Q pesa le prime tre posizioni con lo scalare polare dell'orbita e le ultime due con quelli dei cubi. È invariante per σ. L'intero contributo polare, che è integrale sottraendo gli altri 17 termini, è

    S(x,y,z)=λ(f_x · σ f_y · σ² f_z),

dove f_x è la tupla valutata su x. Il pivot dà f_pivot=1. In particolare λ è integrale sullo span dei prodotti con al massimo un fattore per ciascuna delle tre posizioni di σ. Chiama E l'immagine in A delle f_x. La tupla f_I è **invariante**, con prime tre posizioni zero esatto, e residuo scalare zero perché le tre direzioni dell'orbita hanno traccia zero.

### Se λ è integrale

Passa ad A. La slice centrale polare dipende soltanto dalle parti invarianti di f_x, perché f_I annulla M. Se A0 ha quadrato radicale zero o f_I è in n², questa slice è al più un multiplo di D⊗D (D è il residuo comune, traceless). L'identità binaria diag(B)=B(I,·) forza a zero tale multiplo: non basterebbero gli otto cubi regolari. Quindi A0 è curvilineare e f_I=n+εn². La parte wedge del cluster deve essere nonzero (le tre altre orbite danno al più tre wedge); essa è il coefficiente λ(κ) volte il wedge delle tre forme che leggono il residuo comune e le due coordinate di M. Pertanto κ=n² e λ(n²)=1.

Scrivi le coordinate invarianti di f come D+Hn+Nn² e quelle mobili X,Y in una base in cui σ agisce via (X,Y)→(Y,X+Y). Nell'espansione di S si ottiene esattamente

    O(D,X,Y) + W(D,D,η) + W(H,H,D) + W(X,X,D) + W(Y,Y,D),

dove η=N+λ(n)H+λ(1)D. Infatti tre componenti mobili danno zero, e due componenti mobili con una invariabile danno il residuo invariabile volte la forma X⊗Y+X⊗X+Y⊗Y; la cubica sull'invariante è quella dei momenti di F2[n]/n³. D,X,Y sono tracefree, H(I)=1, e diag(B)=B(I,·) impone η(I)=1. La slice centrale del cluster è D²+D H+H D. Come nel calcolo di C121, il rango residuo è 9 se la forma di traccia duale tra D e H è zero, altrimenti 7 (nel secondo caso l'endomorfismo correttivo è proiettore di rango2). Quindi restano sette cubi trace-active e un cubo tracefree f, che può essere nullo.

Fissate le quattro orbite secondo il template, la mappa diagonale residua C108 deve avere la forma

    F(Y)=D(Y) ξ +(X+Y)(Y) D+ f(Y) f,      ξ=η+H+D traceless.

Il simbolo (X+Y)(input) denota qui la somma delle due forme mobili sullo stesso input. La mappa ha rango≤3. C122 enumera tutti i 9.436 template diagonali di rango≤3, marca una delle quattro orbite, e sceglie quale dei suoi tre fattori è D; sottrae la forma (X+Y)⊗D. Fuori dalla retta D nel primo fattore, il residuo deve essere precisamente la parte corrispondente a f⊗f: se nonzero determina f, altrimenti f è zero o D. Provati quei valori, **nessuno** lascia un prodotto D⊗ξ con ξ traceless. Quindi il caso integrale è escluso già alla mappa diagonale.

### Se λ non è integrale

Sia N il radicale di A0. La proiezione invariabile di E non può avere dimensione1: generando da una parte in M e da costanti si produce al massimo la sola κ di nuovo invariabile, non due direzioni di N. Se ha dimensione3, λ è integrale perché si conoscono le λ di tutte le coordinate invariabili e Nakayama. Quindi la proiezione è span(1,n).

Se le proiezioni di E in M generano M, le medie di f σg e f σ²g aggiunte isolano la componente κ scegliendo due parti mobili indipendenti: σ+σ²=1 su M. Da f σf con parte invariabile n si ottiene poi n²; queste direzioni generano A0. Anche se la parte mobile di E è una sola retta, la presenza in E di un n puro rende disponibili n² e κ separatamente. Se non c'è alcuna parte mobile, A non è generato. Rimane quindi soltanto

    E = span(1, n+x),  con x nonzero in M,

e la proiezione invariabile dei prodotti contiene 1,n,n²+κ. Per non generare A0 è necessario κ=n² nonzero: se la somma non è indipendente da 1,n e fosse n, moltiplicando per n si avrebbe n²=0; allora κ=n e non si genererebbe il secondo radicale invariabile. Se fosse zero con n²=κ=0, di nuovo non si genererebbe. Quindi A0 è curvilineare nel caso eccezionale.

Scegli f₀ vero nella tupla con residuo n+x, e poni t=media di f₀, x₀=f₀−t. Per Nakayama, 1,t,t² sono base degli invarianti di R, e x₀,σx₀ sono base mobile. Scrivi f_y=a+b t+c t²+z x₀+w σx₀. Solo λ(t²) può non essere integrale; chiama p>0 il suo ordine di polo. L'integralità di λ(f_y) dà c≡0 mod 2^p. La media κ₀ di x₀σx₀ ha coefficiente u unità su t²; la media del quadrato di x₀ è −2κ₀, usando x₀+σx₀+σ²x₀=0. I coefficienti su t² di media(f_y σ f₀) e di media(f_y σ² f₀) sono quindi, modulo 2^p,

    b+u z−2u w,    b+u z+u w.

Entrambi nulli per integralità, e per f_y=f₀ implicano u≡−1. Pertanto w≡0 e z≡b. Ogni f_y è congruo ad a+b f₀ modulo 2^p.

Dividendo le correzioni per 2^p, nel tensore ridotto sopravvivono soltanto i prodotti con al più una correzione: due correzioni scompaiono perché λ ha polo p al più. Il termine senza correzioni dà una cubica simmetrica H(D,U) sulle due forme binarie D=a mod2, U=b mod2; è ciclico su un piano, dunque simmetrico. Entrambe sono traceless: f_I è invariante (quindi nessuna coordinata mobile, e z≡b) e ha residuo scalare zero. La parte con una correzione va letta tramite il coefficiente n² della sua media. In A,

    σ(n+x)=n+y,   σ²(n+x)=n+x+y,
    (n+y)(n+x+y)=n²+xy=κ+κ=0.

Quindi non vi è contributo con due fattori U; resta precisamente

    O(L₁,U,D)+O(L₂,D,U)+W(D,D,L₀)+H(D,U)

per tre funzionali binari L_i. La parte wedge richiede O(L₁+L₂,D,U) nonzero. Sostituendolo, la differenza è un'Alt(L₁,D,U) più W(D,D,L₀)+H(D,U), proprio la stessa forma residua già esclusa dai 12.288 controlli al radicale C121. Questo chiude anche il caso nonintegrale e conclude.

**Audit:** il caso integrale finito è fmm_binary_cyclic_five_mixed_local_integral.py → C-FMM-122-F2-five-polar-mixed-local-integral.json. La struttura A0/M e la congruenza modulo 2^p sono necessità esatte, non ipotesi numeriche. L'unico uso del lower bound F2=23 è nella catena di esclusioni precedenti dove indicato.
