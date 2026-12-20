# C830 · Chiusa l'altra carta singolare raw4: nessun asse spento in unilaterale 4D

Contesto C827–C829, ripetizione mista sul P grande e Q cubo puro, V=R+X, dim M(V)=4, con x₀∈X raw spento. C829 chiude la carta I del supporto due. Qui chiudo la carta II, rimasta perché il lemma senza ordinarie della doppia tripla non si trasferisce direttamente.

## Coordinate della carta II

Sulla sola V, usa b₁=d₁β, b₂=d₂β, a₃=cβ, d₁d₂c≠0, b₃ indipendente da β; g₁−g₂=k b₃, k≠0, g₁(x₀)=g₂(x₀)=0, g₃(x₀)≠0. Sono le equazioni lineari di C695/C708: nel supporto due, dopo β∈A e γ₁=γ₂, il caso γ₃≠0 forza γ₁=γ₂=0 e a₃∥β, e l'equazione residua dà g₁−g₂∥b₃. Normalizza g_i(P)=1 per questi tre P-only. Poni A=d₁a₁+d₂a₂ (indipendente da β perché le a_i su V sono indipendenti), B=c b₃, S=ker β⊂V.

Non ci sono contributi ordinari su S³ e sulla slice P di S×S: i primi due hanno b=0 su S, il terzo ha a=0, e le Q-active hanno a=0 su V. Dim M(S)≥3. Da cubica zero e skew zero, come in C828, v|S=0, w|S=λu|S con λ³=−1, e u,f,g sono indipendenti su S (dim immagine 3). Il Gram H_P su S è −2λu², rango1, dunque la proiezione S→R non può avere rango3 e deve averne 2. Perciò S=R_B+X, con R_B un Borel traceless (piano degenere di Gram rango1). Su X, u=w=v=0. Scegli d∈V con β(d)=1, scrivi v|V=c_v β, e definisci γ(s)=tr(s_R d_R) su S. Le forme γ,u sono indipendenti: γ vede la normale nilpotente del Borel, mentre u è la coordinata diagonale. Entrambe annullano X.

Dalle due righe della slice P su S,d ottieni per alcuni h_l,h_r
A|S=γ−h_l u−c_v f,  B|S=γ−h_r u−c_v g.
Su X×V e V×X ciò dà A|X=−c_v f|X, B|X=−c_v g|X. Per tutti i x∈X, β(x)=0.

## c_v≠0: la proiezione bilineare espelle una delle gambe da X

Su (s,z,d) con s,z∈S, la traccia fisica è a scala (γ∧u)(s,z): in un Borel il prodotto dei due blocchi sl₂ è scalare più un multiplo alternante del nilpotente. La tripla raw dà una forma multipla di u² su S×S perché sui due ingressi S tutti i suoi raw sono multipli di u. La binaria dà c_v g(s) f(z). Le ordinarie rimanenti danno g₂(s)A(z)+b₃(s)Υ(z), con Υ=d₁ k a₁+c g₃: si espande direttamente usando g₁−g₂=k b₃. Proiettare il primo slot modulo B|S e il secondo modulo A|S uccide le ordinarie; la binaria diventa
(γ−h_r u)⊗(γ−h_l u)/c_v.
Se in entrambi i quozienti le due forme γ,u fossero indipendenti, il coefficiente γ⊗γ sarebbe 1/c_v sul raw, contro zero in traccia+tripla. Quindi una fra A|S,B|S è nonzero e appartiene a span(γ,u). Dalle equazioni precedenti f oppure g appartiene a span(γ,u), di conseguenza annulla X.

Se f|X=0, H_P(X,Y)=0 e la slice P su X×Y avrebbe rango≤1: a₃|X=0 e A|X=0 rendono le altre due a proporzionali lì, mentre tutte le a Q-active muoiono su X. Impossibile. Dunque g|X=0, f|X≠0; segue b₃|X=0 e tutte le b P-only muoiono su X.

Scrivi g_*=g₁|X=g₂|X. Per x∈X, il bilineare fisico T(x,z,z') su V² è zero; la sola raw visibile in x è f. Espansione:
β⊗[c_v f(x)(g−g₂)+(d₁ k a₁(x)+c g₃(x))b₃]+g_*(x) A⊗β=0.
Essendo A indipendente da β, g_*=0 e l'espressione fra parentesi quadre è zero. Scegli x con f(x)≠0: g₂=g+ν b₃ su V e g₁=g+(ν+k)b₃. Per l'ordine positivo T(r,x,y)=y r x, r∈R, le due Q-active muoiono in ogni rotazione (a,b annullano R, a annulla X, b annulla Y). Sopravvivono solo
g₁(r)a₁(x)b₁(y)+g₂(r)a₂(x)b₂(y)+b₃(r)g₃(x)a₃(y)+g(r)f(x)v(y).
Dunque tutto il blocco dipende solo dalle **due** forme g(r),b₃(r), mentre già il sottospazio R=sl₂ richiede 3. Contraddizione.

## c_v=0

Ora A|X=B|X=0, tutte le b P-only annullano X, g₁|X=g₂|X=g_*, le tre a su X hanno rango ≤1. Il raw su V³ con x∈X è zero (tripla spenta in x, v spenta su V). La stessa identità bilineare si riduce a
β⊗[(d₁ k a₁(x)+c g₃(x))b₃]+g_*(x) A⊗β=0.
Poiché A indipendente da β, g_*=0 e g₃(x)=−d₁ k a₁(x)/c. Scegli x₁≠0 nell'annullatore comune delle tre a su X. Le P-only si annullano sulla slice x₁ perché tutte tre le gambe la ignorano. Le Q-active ancora muoiono nel blocco positivo (r,x₁,y) per i supporti. Delle raw può contribuire solo f(x₁)v(y)g(r), di rango≤1 sulla coppia R,Y, mentre r↦r x₁ da sl₂ ha rango 2 per ogni x₁≠0. Contraddizione.

**Conclusione:** in tutto il profilo misto sul P grande, su qualsiasi ala con immagine raw unilaterale di dim 4 la mappa sull'ala esterna è iniettiva. Anche l'ala interamente spenta è esclusa indipendentemente da dim U trasferendo C727 (usa solo che tutto il raw è spento lungo ciascun x). Restano gli eventuali assi singolari con dim raw unilaterale ≤3, e le ali iniettive. Non è un'esclusione dell'intera firma né rank22 globale.
