# C-FMM-130 · Integrabilità per sei cubi polari a ogni ordine

Nella classe rank22, quattro orbite wedge **nonpolari** e soli sei cubi polari, la somma polare è un tensore integrale. Con normalizzatore di pivot comune, sia L l'anello 2-locale (eventualmente esteso non ramificatamente), R il sottanello di L^6 generato dalle valutazioni delle coordinate normalizzate dei sei punti, A=R/2R ed E il sottospazio delle coordinate in A. La forma cubica è T=λ(g_x g_y g_z), dove λ pesa gli scalari locali. Le coordinate lineari contengono il valore unità del pivot. Dim A≤6, ed E genera A. **Il funzionale λ è integrale**. Di seguito si chiudono entrambe le possibili eccezioni filtrate, anche quando il pivot va inizialmente scelto in una estensione.

## Una forma non abbastanza grande

Supponi che la riduzione del cluster sia una somma di (i) una cubica simmetrica su U, dim U≤3; (ii) un tensore simmetrico con almeno due fattori in D, per D⊆U e dim D≤2. Nella slice centrale B_T=T(I,·,·), il blocco fuori U×fuori U è zero; scriviamo le componenti (ii) con esattamente un fattore fuori U tramite coefficienti H_{ij} indicizzati da due fattori in una base di D. Se tr|_D=0, il blocco incrociato è zero. Altrimenti scegli a,b di D con tr(a)=1,tr(b)=0. Il blocco incrociato ha righe H_{aa},H_{ab} nelle direzioni a,b. Nella doppia contrazione B_T(I,·), la componente fuori U vale proprio H_{aa}. Il difetto diag(B_T)+B_T(I,·) è zero (vale per il bersaglio tr(YZ), per ogni cubo, e le quattro orbite regolari traceless hanno slice centrale nulla). La diagonale di B_T ha supporto in U, quindi H_{aa}=0. Il blocco incrociato ha pertanto rango ≤1; rango B_T≤dim U+1≤4. Con soli quattro cubi regolari questo non raggiunge rango9.

## Dim E≥3

Scrivi E^j per lo span dei prodotti di ≤j fattori. Se E³=A, Nakayama prova che λ è integrale. Se dim E≥4 la crescita stretta fino ad A forza E³=A. Se dim E=3, l'unica eccezione è dim A=6, con dimensioni 1,3,4,5,6 ai gradi 0,1,2,3,4.

Nel graduato, considera la forma bilineare commutativa p su E/E⁰ con valori in E²/E. La moltiplicazione di un generatore con E²/E è un funzionale nonzero α verso E³/E². L'associatività impone p(x,y)α(z)=p(y,z)α(x), quindi p è un multiplo nonzero di α⊗α. Scegli t con α(t) nonzero e u nel kernel di α. Allora 1,t,u,t²,t³,t⁴ danno una base: t²,t³ ai gradi dichiarati; se t⁴ fosse nullo al grado4, anche u t³ sarebbe nullo (u t∈E e u t²∈E²), impossibile poiché E genera. Inoltre tu,u²∈E. In A, scrivi tu=α0+β t+γu e cambia u←u−β. Scrivi dopo il cambio u²=A0+B t+C u. Confrontando t u²=u (tu) nella base (1,t,u,t²) si ottengono successivamente B=0, A0=0, α0+γβ=0. Quindi **tu=γu, u²=C u** in A. Il sollevamento del cambio di u resta un valore di coordinata (combinazione lineare con il pivot).

Al più λ(t⁴) può avere un polo ν>0. Per ogni coordinata g, λ(g), λ(tg),λ(t²g) sono integrali. Nella base sollevata (1,t,u,t²,t³,t⁴) questi tre vincoli sono triangolari sui coefficienti di t⁴, t³, t² (t⁵ e t⁶ si espandono integralmente; i contributi 1,t,u sono sempre di grado≤3); tutti e tre sono divisibili per 2^ν. Scrivi allora g=a+b t+c u+2^ν h. La parte senza correzioni è cubica su U=span(a,b,c). Termini con almeno due correzioni svaniscono; il resto si calcola con μ=2^ν λ mod2. In A, μ(u)=0 e u genera l'ideale di dimensione1 dato dalle due identità; dunque μ annulla ogni prodotto contenente u. La correzione ha quindi due fattori in D=span(a,b). Per la forma precedente si ha contraddizione.

## Dim E=2

E è generato da 1 e t; per Nakayama le potenze di t sino alla dimensione di A meno uno sono una base. Il caso dim A≤4 è integrale; dim5 segue come C120, imponendo divisibilità a tutti i 3 coefficienti alti. Nel caso dim6, λ può avere poli solo su t⁴ e t⁵. Sia ν l'ordine massimo, e M la matrice modulo 2^ν delle tre funzioni 2^ν λ(t^i g) (i=0,1,2) sui coefficienti alti t²,t³,t⁴,t⁵. Essa riduce a

    0  0  a  b
    0  a  b  c
    a  b  c  d

con (a,b)≠(0,0). Il minore delle prime tre colonne se a=1, o delle ultime tre se a=0, è unità. Pertanto il kernel modulo 2^ν è di rango1, generato da una u con una coordinata alta unità. Ogni g è a0+b0 t+c0 u+2^ν h. Poiché E ha dimensione2, c0 è sempre pari. Se qualche c0 è nonzero modulo 2^ν, poniamo k=min val(c0)≥1 e u'=2^k u; in caso contrario eliminare u'. Ora t,u' e 1, a meno di una correzione in 2^ν R, sono combinazioni integrali delle coordinate (scegli la coordinata che realizza k e inverti il quoziente unità). Dunque i loro momenti di grado≤3 sono tutti integrali. La parte principale è una cubica in al più tre direzioni; nelle correzioni con una sola 2^ν h il generatore u' scompare modulo2, dunque gli altri due fattori giacciono in D=span(a0,b0). Contraddizione come sopra. Infine dim E=1 implica A dimensione1, già coperta.

## Discesa del pivot

Se non c'è pivot comune F2, lo si prende in un'estensione non ramificata finita il cui campo residuo è più grande di sei. La contraddizione utilizza il difetto centrale **solo dopo ridiscendere la struttura dei due supporti**, non applica in modo errato una relazione di Frobenius binaria nel campo esteso.

Se dim E=2, i punti residui (almeno tre senza pivot) generano D, che è F2-razionale. Anche con dim E=3, se il loro span ha dimensione3, esso è tutto U ed è F2-razionale. D allora si recupera come supporto congiunto della componente del tensore con esattamente un fattore fuori U, quindi il D minimo necessario è pure F2-razionale (o nullo). Se invece lo span dei punti è di dimensione2, nel piano risultante ci sono al massimo tre distinti punti binari. Nel modello dim E=3 con tu=γu,u²=C u, i valori dei punti costituiscono un'immagine affine di dimensione1 nelle coordinate (t,u). Se t è costante, u ha al massimo due valori, impossibile per ≥3 punti. Se t non è costante, u=a+b t sui punti. Se u non è identicamente nullo, (t−γ)(a+b t)=0 impone al più due t e dunque al più due punti. Pertanto u si annulla sui punti e questi generano precisamente D, definito su F2.

Quando D è noto su F2 ma U non lo è ancora, scegli un complemento binario di D. La parte del tensore con almeno due fattori nel complemento (quindi non proveniente dalle correzioni) proviene da una cubica su U/D di dimensione≤1 in ogni suo fattore nel complemento. La linea minima di supporto in tale complemento è generata da contrazioni di un tensore binario, quindi è definita su F2, oppure la parte è zero e non serve una terza direzione. Si recupera un U binario di dimensione al più3. Questo giustifica l'applicazione del lemma di rango sulla slice.

## Dopo integrabilità

Un cluster singoletto è impossibile, usando l'idempotente dato dal resto cinese (i fattori monici dei gruppi con residue distinti hanno risultanti unità). Rimangono fino a tre cluster. Tre cluster sono coppie: l'integrabilità separata delle loro somme discende dall'estensione, e ciascuna coppia a qualsiasi ordine riduce a W. Per vederlo, normalizza sul pivot comune alla coppia; l'integrabilità dà λ_1+λ_2 e λ_2(b−a) integrali, e i termini quadratici nello scarto 2-divisibile scompaiono. Il controllo C126 esclude tre W (non richiede alcuna altra informazione sui loro ordini). Per al più due cluster si può prendere il pivot binario già all'inizio. Restano i quozienti Gorenstein C127–C129.
