# C-FMM-266 · Nemmeno due GL₂ addizionali consentono una fusione nella carta mista ciclica

Estende C263: dopo il seme continuo ciclico misto (parametri t,u,v, definiti in C263), **qualsiasi sequenza di al più due flip GL₂ addizionali, non necessariamente ciclici o simultanei, non può creare una coppia con due gambe proporzionali**. Vale in caratteristica zero complessa. Il risultato non tratta input iniziale di flip indipendenti non ciclici, tre o più flip ulteriori, altre operazioni di ricompressione, o un rank22 generale.

**Disgiunti.** Il secondo flip agisce su una coppia che aveva già contatto nel seme (il primo non ne tocca i termini). Un'eventuale nuova fusione deve coinvolgere una nuova colonna da ciascuna coppia, altrimenti sarebbe già possibile con un solo flip, escluso da C263. Per ogni gamba una colonna modificata sta nella retta condivisa della sua coppia o nel piano delle due gambe originali, indipendentemente dal parametro del flip. Le due rette/piani delle coppie devono intersecarsi in almeno due modi. C264 verifica, simbolicamente con i minori annessi e condizioni dei contatti C260, **34 coppie compatibili e 102 scelte dei due modi**: nessun punto. Si fissa il primo modo a 0 per rotazione prima del primo flip. Nessuna ipotesi sulle scale nelle coppie.

**Sovrapposti.** Ripetere il flip sulla stessa coppia equivale a uno solo. Altrimenti la prima coppia (i,j) condivide il modo 0, e dopo il primo flip una sua nuova colonna i viene a condividere con k un modo m∈{1,2}. Non può essere il modo 0 perché non c'erano triple di rette. L'appartenenza della forma k al piano originario (i,j) nel modo m è necessaria; C262 trova esattamente **10** rotte simboliche. Il secondo flip usa quindi (i,k). Una fusione coinvolgente soltanto le tre colonne originali (i,j,k) è impossibile: nel modo n=3−m la forma k è fuori dal piano (i,j) (C261 esclude la doppia appartenenza); e il flattening in n ha rango3, perché i tre fattori prodotto negli altri due modi sono indipendenti (i,j condividono la prima forma, k non la condivide). Una fusione con una quarta colonna l immutata richiede, in almeno due modi:

- modo 0: la forma di l sta in span della prima forma condivisa A e di k₀;
- modo m: l e k condividono già la retta (essa è la gamba fissata dal secondo flip);
- modo n: la forma di l sta in span(iₙ,jₙ,kₙ), allargamento dell'effettivo piano variabile del secondo flip.

C265 ha esaurito **600** combinazioni di queste necessità come sistemi polinomiali esatti (10 rotte ×20 colonne estranee ×3 scelte di due modi). Tutte incompatibili anche prima dei vincoli sulle scale. Non serve risolvere la seconda rifattorizzazione.

Riproduzione: fmm_Ballard_GL_two_mixed_disjoint_flip.py, fmm_Ballard_GL_two_mixed_new_contact_ideals.py, fmm_Ballard_GL_two_mixed_overlapping_flip.py. Gli output C264/C265 non sono scansioni numeriche o reticoli.
