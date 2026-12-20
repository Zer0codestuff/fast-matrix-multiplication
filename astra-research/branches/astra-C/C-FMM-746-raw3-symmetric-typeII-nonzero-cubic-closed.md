# C746 · Type II simmetrica, raw 3D, cubico raw nonzero: chiusura

Contesto residuo C732, dim U=3, ala rank raw(X)=1 con x₀ spento e Type II. Supponi S simmetrica, cioè `u=k b₃+ρβ`, dove `u=a₁−a₂`, `a₃=kβ`, `g₁−g₂=−γ₃ k b₃`, k,γ₃≠0. Ne segue B⊂A e tutte le a e b uccidono K. La cubica raw F su U ha quindi tutte le prime derivate nulle sul piano raw di K, poiché su K²×V le ordinarie muoiono e la traccia fisica simmetrizzata in due K è zero. Se F≠0, `F∥ℓ²L` col fattore ℓ che definisce quel piano. Ma il cubico ordinario è divisibile per β, e β∈A; quindi β∈U*, e nello spazio `A∩U*` di dim1 si ha **β∥ℓ**. Assorbo le scale per scrivere il cubico ordinario come β² L (segno e fattore 3 incorporabili).

Sia D₀ il kernel raw in V, e d₀∈D₀ con parte interna r₀≠0. In particolare β(d₀)=0. Dalla riga S(d₀,·) si ricava `u(d₀)β=tr(r₀r_·)≠0`: β è interna e u(d₀)=k b₃(d₀)≠0, perciò b₃ non raw. L'identità dei cubi

`k b₃(g₂+g₃−γ₃ a₁)+ρ β g₂ = β L`

impone `g₂+g₃−γ₃a₁` proporzionale a β (fattorizzazione, b₃ non proporzionale a β). Se ρ=0, L sarebbe a scala b₃, contraddizione perché L è raw. Dunque ρ≠0 e g₂≡L/ρ (mod b₃). L'alternanza ordinaria è perciò a scala `b₃∧β∧L`, nonzero perché altrimenti il supporto della vera alternanza sarebbe solo raw U*≠R*. In particolare β,L sono indipendenti. Anche l'alternante raw su U* contiene β∧L, quindi β,L sono **entrambe interne** (supporto della vera alternanza è R*). Sia v₀ la direzione nonzero dell'immagine raw di X, annullata da β,L. Poiché S(X,·)∥β, si ha **H(v₀,·)∥β** su U.

## Riduzione del cubico puro a due forme quadratiche

H simmetrica implica Ω|U=0. U è una Lagrangiana 3D nel raw 5D degenere, contiene la media e; usa coordinate m per la media f, −λm per g e due coordinate centrate. Siano Q_f=f_+f_− e Q_g=g_+g_− le quadratiche Fourier centrate. A scale, il cubico raw ha forma

`F = Γ_f(1−λ²)m³ −3Γ_f m(Q_f−Q_g) + F₃`,

con `F₃=Γ_f(f_+³+f_−³)+Γ_g(g_+³+g_−³)`. H non ha misto tra media e centrato e ha media di quota Γ_f+Γ_gλ²≠0, e sul centrato la forma simmetrica è a scala `−Γ_f Q_f−Γ_g Q_g`. Le due proiezioni Fourier hanno o entrambe rango2 o entrambe al più1, per la bilineare skew che si cancella.

### λ≠1

Il coefficiente m³ nonzero e l'assenza di m² impongono `F=Γ_f(1−λ²)(m−j)²(m+2j)` per un covettore centrato j≠0, perché β,L indipendenti. Quindi β∥m−j, L∥m+2j, v₀ centrato con j(v₀)=0. Dal blocco separato della media, H(v₀,·)∥β forza **H(v₀,·)=0** (β ha parte media nonzero). Inoltre `Q_f−Q_g∝j²` implica che le righe polarizzate di Q_f e Q_g in v₀ sono uguali. La somma pesata H che è zero e Γ_f+Γ_g=2 impongono che **entrambe** siano zero. Se i due Fourier sono pieni, è impossibile per nondegenerazione. Altrimenti ciascuno ha una sola direzione e una direzione nonzero di v₀ deve stare in un blocco Fourier puro (quadratica identicamente zero). Possono essere entrambi puri soltanto se Q_f−Q_g=0, vietato perché j≠0. Unico blocco puro nonzero in v₀ dà allora F₃(v₀)≠0; il blocco nonpuro lo annulla. Ma F(v₀)=0. Contraddizione.

### λ=1

Assenza di m³ e m² forza β indipendente dalla media. Allora `H(v₀,·)∥β` implica m(v₀)=0. Se L non avesse parte media, β,L indipendenti sul centrato costringerebbero v₀=0. Quindi `L=d m+c β`, d≠0, perché la sua parte centrata si annulla sulla retta v₀ insieme a β. Ne segue `Q_f−Q_g∥β²` a scala nonzero, e `F₃∥β³` (ammesso che il suo coefficiente sia zero).

Se due blocchi centrati deboli, Q_f e Q_g sono quadrati lungo due direzioni indipendenti. La differenza rango1 forza uno dei due quadrati 0, e il raw v₀ vive in quel blocco Fourier puro, con F₃(v₀)≠0. Contraddizione. Se due proiezioni centrate piene, Q_f e Q_g hanno lo stesso determinante perché il grafico mette in anti-isometria le due forme skew (λ=1, determinante −1). La differenza di rango1 c β² a determinante invariato forza che β sia isotropa per la metrica duale di Q_f, ossia β è una delle due coordinate Fourier. Chiama β∥v e Q_f=u v. Allora `Q_g=uv+θ v²`, θ≠0, e le due forme Fourier g sono a scale reciproche `j v` e `j⁻¹(u+θv)`, in un ordine. Ma F₃ è a scala `u³+v³+j³ v³+j⁻³(u+θv)³`, il cui coefficiente u²v è 3θj⁻³≠0; non può essere un multiplo di v³. Contraddizione.

Dunque la Type II simmetrica richiede **F raw identicamente zero**. Il caso F=0 è affrontato separatamente in C747. Nessuna conclusione per la skew di C733 o la formula generale rank22.
