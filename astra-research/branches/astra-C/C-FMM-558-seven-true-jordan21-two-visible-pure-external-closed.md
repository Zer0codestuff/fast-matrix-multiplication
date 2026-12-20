# C558 · Jordan(2)+1 con due triple visibili: escluse le due autorette pure esterne

Contesto C540/C548: due triple, entrambe con almeno un Fourier che vede N, K∩D0 e L∩D0 rette, e tutte e cinque le gambe ordinarie su ognuno dei due lati sono indipendenti già su D0. Le due slice isolanti f_i sono invertibili, con p_i=p(f_i) e q_i=q(f_i) nonzero e p₁/q₁≠p₂/q₂. Qui supponi che la retta proiettata di K∩D0 sia X₁ (E13); l'altra è la stessa sul quoziente. Normalizza `r=X₁+aN`, `s=X₁+bN`. Sia v=tr(X₁·) e w=tr(N·), covettori indipendenti su D=F^⊥.

## La retta è comune in D, e i due centrati condividono un piano

Per la tripletta i, `H_i(r,N)=H_i(N,s)=0` e `H_i(r,r)=H_i(s,s)=0`, dalle equazioni su D0 e dal pairing vero (N è radicale; X₁ non si accoppia con sé). Poiché i Fourier di i valutano N non entrambi zero, e le valutazioni su r/s sono nonzero per l'iniettività delle slice invertibili su M, ciascuna delle tre valutazioni r,s,N è supportata sulla **stessa unica coordinata Fourier** della i-esima tripla, usando quattro equazioni appena scritte (il prodotto su r/s è zero, e il pairing incrociato con N forza la stessa coordinata su N). Denota questa forma attiva U_i e l'altra V_i, scambiando eventualmente ω e ω².

Si possono usare le slice isolanti su **tutto D**, con input r (sinistra) o s (destra): medie e cubo sono in G e annullano r,s, quindi tutti i termini centrali bilineari aggiuntivi svaniscono; a sinistra/destra ordinaria si annulla per K/L. Le covarianti `β_{f_i}(r,·)=p_i(v+aw)` e `β_{f_i}(·,s)=q_i v+b p_i w` sono quindi entrambe proporzionali al medesimo V_i. Per indipendenza di v,w questo impone `a=b p_i/q_i` per i=1,2. Pertanto a=b=0 e r=s=X₁ è nel doppio kernel **su D**, e V₁,V₂ sono entrambi proporzionali a v su tutto D.

Ora `tr(r²y)=0` per tutti y∈D. Su (r,r,y) le ordinarie muoiono per il doppio kernel; i termini con una media hanno coefficiente dalla quadratica centrata su (r,r), che è zero per V_i(r)=0; il cubo muore. Resta esattamente `∑Γ_i U_i(r)^2 U_i(y)=0`. Poiché coefficienti e valutazioni sono nonzero, U₁,U₂ sono proporzionali **su D**. Possiamo dunque scrivere entrambe le forme centrate in termini di u e v, con `u(r)=1`, `u(N)≠0`, `v(r)=v(N)=0`.

Per f generico, linearità e slice isolanti danno `H(f)(r,·)=p(f)v`, `H(f)(·,r)=q(f)v`; e H(f) ha solo i due termini incrociati nel piano comune. Quindi su D
`H(f)=p(f) u⊗v+q(f) v⊗u`.

## Collisione dei supporti delle destre

Su D0² tutte le medie/cubo spariscono. Nella slice A (p=0,q=1), la parte ordinaria è `S_A=β_A−v⊗u`. La matrice vera β_A ha tre righe indipendenti sulle forme a sinistra Y₁*,Y₂*,X₂*: le corrispondenti destre sono X₁*,X₂*,Y₁* (identificando v=Y₁*). La sottrazione cambia solo la prima destra in `X₁*−u`, che vede N nonzero e pertanto è indipendente dalle altre due. Ne segue rank S_A=3, supporto sinistro invariato e supporto destro che contiene v. Esattamente tre ordinarie hanno coefficiente g_j(A)≠0 per l'indipendenza dei cinque fattori ristretti a D0. Queste tre sinistre scompaiono su `R_A=⟨h,N,X₁⟩`.

Nella slice complementare I−A (p=1,q=0), su R_A restano dunque solo le altre due coppie ordinarie. La riga X₁ di `S_{I−A}` è zero; quella h è `2h*−u(h)v`, quella N è `−u(N)v`. Ciò dà precisamente il piano destro `⟨h*,v⟩`. Ma v è già nello span delle tre destre precedenti, quindi tutte e cinque le gambe destre non possono essere indipendenti su D0. Contraddizione.

Trasponendo e scambiando le due posizioni coerentemente con tr(xyz), e permutando 1↔2 per ristabilire N=E12, il caso puro Y₂ equivale a X₁. Quindi sono esclusi entrambi.

**Residuo:** se le due triple sono visibili, resta h (con due forme esterne distinte, C548), oppure una retta genuinamente mista dentro ⟨X₁,Y₂⟩ alla collisione ρ=−1. Se una sola vede N, C548 dà le restrizioni di rango ma non un'esclusione.
