# C640 · Grande P ripetuto dalla binaria e dal cubo: esclusione

Firma p7 F2 split all-active, h_out=1, binaria + cubo al nodo P rank2, tripla singleton sul Q rank1. Conserva C639: entrambe le famiglie ordinarie sono indipendenti (kernel K,L dim2); H_Q è interamente su X+Y. Normalizza i due fattori attivi della binaria al nodo P, con restrizioni su D f,g, e chiama v≠0 il fattore inattivo con la scala effettiva. Il cubo ha peso 2 e fattore normalizzato su D −v/2. Quindi
`H_P=f⊗v+v⊗g+v⊗v/2` (scambiare f,g se si traspone),
e su D³ i termini al nodo P sono il prodotto ciclico f,g,v più il cubo pesato. In particolare il cubico è zero dove v=0.

**Rango 1 impossibile.** Se H_P ha rango1, uno di f,g è multiplo di v; non entrambi perché il wedge binario è vero. Per fissare l'orientamento prendi H_P=(f+κ v)⊗v. L'immagine β_P(·,L)=H_P(·,L) ha rango≤1, quindi scegli s≠0 in L∩X. H_P(·,s)=0 implica v(s)=0 e dunque i termini ripetuti su (s,s,s) sono nulli. La vera traccia cubica e β_Q(s,s) sono zero perché s∈X, e le ordinarie muoiono su (s,s,s). Le tre deviazioni singleton, a somma zero, hanno quindi secondo e terzo momento zero e si annullano tutte. Segue β_Q(·,s)=0, assurdo. Il caso opposto si dualizza.

**Rango 2.** I due ragionamenti di iniettività si applicano ora a entrambi i lati: se r∈K∩Y, H_P(r,·)=0 implica v(r)=0 perché g,v sono indipendenti, e si forza d_Q(r)=0 mediante quadratico/cubico puri; dunque r=0. Dualmente L∩X=0. Poiché β_P(K,·) e β_P(·,L) hanno così entrambe dimensione2, il supporto destro `span(v,g)` di H_P è contenuto in R+Y, e quello sinistro `span(v,f)` in R+X, come β_P. Pertanto v∈R*. S_P=β_P−H_P ha rango al massimo3 perché il kernel sinistro contiene Y⊕K, e almeno3 dal bound di rango; dunque rango esattamente3.

Sul blocco X×Y, S_P resta il pairing invertibile. Eliminandolo, il complemento di Schur su R×R è rango1 della forma
`B=β_R−f_R⊗v−v⊗g_R−c v²`
per uno scalare c. Su ker(v)×ker(v) coincide con il Gram di traccia, così questo piano è degenere e n=β_R⁻¹v è un vettore nonzero isotropo in R=sl₂, con n²=0. Il Gram ristretto al piano ha rango1 e radicale Cn, perciò in una fattorizzazione rank1 B=a⊗b le due forme ristrette al piano sono nonzero e annullano n. Quindi B(n,·)=B(·,n)=0 e f_R(n)=g_R(n)=1. Poiché v(n)=0, anche le parti miste di S_P con n sono zero; così n annulla entrambe le slice S_P,S_Q ai due lati. Le cinque famiglie essendo indipendenti e attive, n sta quindi in K∩L.

Infine T(n,n,d)=tr(n²d)=0. Q e cubo si annullano perché le prime due valutazioni su n sono zero; le ordinarie scompaiono per n∈K∩L. Nella binaria resta soltanto f(n)g(n)v(d)=v(d), impossibile. Chiude il tipo indicato, non tripla+cubo né nodo piccolo ripetuto da eccezione e cubo.
