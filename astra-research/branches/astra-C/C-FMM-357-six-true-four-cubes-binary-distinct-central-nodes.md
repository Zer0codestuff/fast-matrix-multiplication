# C-FMM-357 · p6+4, una eccezione binaria e quattro nodi dei cubi distinti: esclusione su ℂ

Assumi F diagonale 3D, sei wedge veri e attivi, una sola eccezione esattamente a due tracce, quattro cubi con direzioni centrali nonzero e tutte diverse. La λ centrale dell'eccezione non deve essere distinta dai quattro. L'eccezione si scrive `cyc(λ+u,λ+v,w)`, λ identificata con forma centrale pura, w∈D=F^⊥ nonzero. Su F² la sua sola uscita quadrata è λ² w; nessun contributo su F³. Le quattro forme centrali (ell_j) dei cubi danno il Fermat, coi pesi nonzero δ_j, e generano dim3. I quattro quadrati sono indipendenti. Dalle uscite fuori F segue che ogni cubo è (delta_j(ell_j+c_j w)^3), dove (c_j) univoci da
`Σ δ_j c_j ℓ_j² = −λ²`.
Le modifiche sulle slice i di D sono
`H_i=λ_i(v⊗w+w⊗u)+κ_i w⊗w,quad κ_i=Σδ_j c_j²ℓ_j(P_i)`.
I contributi dei cubi su D³ sono un solo multiplo di w³.

## Se λ è una coordinata pura
Sia λ=x₁ (normalizzazione λ(I)=1). L'unica soluzione per il quoziente è (c_j=-ell_j(P₁)): la polarizzazione del Fermat dà (sum δ_jell_j(P₁)ell_j²=x₁²). Di conseguenza (kappa_1=1, kappa_2=kappa_3=0) e (sum δ_j c_j³=-1), ancora per polarizzazione. Si ricade **esattamente** nelle slice su D e nella valutazione cubica di C331 (H=v⊗w+w⊗u+w⊗w, contributo dei cubi −w³), quindi impossibile. La dimostrazione C331 su D non richiede la forma individuale dei cubi una volta che questi contributi complessivi coincidono.

## Se λ coincide con una direzione dei cubi
Poiché i loro quattro quadrati sono indipendenti, soltanto il cubo su quel nodo può avere c_j≠0. Quindi (κ) è proporzionale a λ e (H_i=λ_i H). In un kernel comune sinistro delle cinque ordinarie, le (\beta_i(r,·)=λ_i H(r,·)) hanno supporti entranti disgiunti: se λ ha due coordinate nonzero, H(r,·)=0 e r=0, impossibile. Si forza λ pura, già esclusa.

## Se le cinque direzioni sono distinte e λ non pura
Se nessun quadruplo è collineare, i cinque quadrati sono indipendenti, come in C347, contro la relazione di compensazione. Se quattro sono collineari, devono includere λ (le quattro (ell_j) sole generano dim3). Come C352, il piano dei quattro è quello di due coordinate, 1,2, e il cubo isolato è P₃: derivando Fermat lungo l'annullatore del piano ottieni un quadratico di rango1. Quindi κ₃=λ₃=0, λ₁λ₂≠0.

Per r nel kernel comune sinistro delle ordinarie, w(r)=0 implicherebbe (\beta_i(r,cdot)=λ_i v(r)w). I supporti disgiunti per i=1,2 darebbero v(r)w=0 e poi r=0. Dunque w è iniettivo nei kernel sinistro e destro; essi sono rette e le cinque coppie ordinarie indipendenti. Poni (f=λ₂P₁−λ₁P₂). Se (kappa=λ₂κ₁−λ₁κ₂=0) le due modifiche sarebbero lo stesso H a scala, e i supporti disgiunti darebbero r=0 come prima. Dunque κ≠0, e (\beta_f(r,cdot)=κw(r)w) nonché la relazione duale impongono w nel piano interno R=span(12,21).

Nella slice f, (S_f=\beta_f−κw⊗w) ha il suo blocco esterno X×Y di rango2 (X=span(13,23),Y=span(31,32)) e un blocco interno R×R di rango≥1. I suoi supporti sono in (R+X) e (R+Y), quindi nessuna coppia può essere condivisa con β₃ (supporti Y×X). Delle cinque coppie indipendenti, β₃ ne usa due e S_f esattamente tre. Tutte sono dunque coppie (Y×X) oppure ((R+X)×(R+Y)). Le matrici ordinarie sono **zero** sui blocchi (R×X) e (Y×R); anche le matrici vere β₁,β₂ lo sono. In tali blocchi H_i si riduce a λ_i w⊗u_X e λ_i v_Y⊗w rispettivamente. Da w≠0, λ_i≠0: (u_X=0, v_Y=0).

Ora prendi le slice con f=P₁,P₂,E12,E21 e proiettale sul blocco esterno X×Y. Nei primi due casi H_i è zero nel blocco (w interno). Nei secondi l'eccezione ternaria su D non contribuisce: per poter usare la sua gamba w, f deve occuparla e quindi l'ordine rimanente è u⊗v, con parte esterna Y×X. I cubi su D sono tutti w³ a scala, dunque pure zero negli argomenti esterni. Le ordinarie rappresentano tutte queste quattro slice nello span delle sole tre proiezioni X×Y di coppie di S_f: quando il primo argomento è interno E12/E21 e occupa una gamba traceless, l'altra traceless finisce sul lato opposto (X in colonna o Y in riga) e la proiezione è zero. Quelle di β₃ non contribuiscono. Però le quattro vere slice sono 13⊗31,23⊗32,23⊗31,13⊗32, indipendenti. Contraddizione.

Combina con C351 per il caso di un cubo completamente traceless. Restano ripetizioni fra le direzioni dei cubi, con coefficienti/uscite nonpuri, e il tipo duali×campo.
