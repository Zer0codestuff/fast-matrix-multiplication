# C714 · Ultima carta singolare piena: β non può annullare tutta X

Contesto C713, U=V/Cx₀ 4D, entrambe le triple raw piene, ℓ interna condivisa, N=ker a₃∩ker b₃=rad Ω|U. Poni e=(1,1,1;−λ,−λ,−λ), ν=(p,q) a medie separate zero. I due blocchi centrati p,q sono nonzero. Le coordinate Fourier di p sono a,b e di q c,d. La cubica raw F è (a scale note) `−(β²u₀+a₃b₃g₃)`; la vera metrica fisica G, tr(r r'), è `H+κβ²+a₃⊗b₃`. Il fattore κ è nonzero. β|N è nonzero e annulla il punto singolare obbligatorio z∈N. Scrivo H_z per la Hessiana simmetrica di F valutata in z.

## Vincoli Hessiani

Per qualunque n∈N indipendente da z, `H_z(n,·)` è un multiplo di β, perché n annulla a₃,b₃, e β(z)=a₃(z)=b₃(z)=0. Poiché β|N≠0, `H_z(n,n)=0` implica l'intera riga H_z(n,·)=0.

Se z=μe+ν (punto visibile), C713 dà ab=μ²−t² e cd=λ²μ²−t², entrambi nonzero. Prendi n=e: `H_z(e,e)` è proporzionale a Γ_f(1−λ²)μ. La sua riga sulle deviazioni è, a fattore comune nonzero, `Γ_f(−a b_w−b a_w+c d_w+d c_w)` (le medie di e nel secondo blocco sono opposte e pesate da −λ). Questa riga non può svanire su tutto U quando il suo coefficiente medio è zero: per essere proporzionale alla normale Ω(ν,·) chiederebbe che p,q fossero autovettori di J, mentre ab,cd sono nonzero. Dunque **λ≠1, μ≠0** per il punto visibile; β è determinata a scala da H_z(e,·).

Se z=e (λ=1), usa n=ν. La riga H_e(ν,·) sulle deviazioni è lo stesso funzionale sopra, con parte media zero. La diagonale su ν è proporzionale a cd−ab. Se ab≠cd, β è determinata a scala da questa riga. Se ab=cd, la riga deve essere zero su U, e l'unica possibilità è p,q autovettori Fourier di J con autovalori opposti; in particolare ab=cd=0. Non si può avere ab=cd≠0.

## Contraddizione sotto β|X=0

Prendi x nonzero nella retta X/Cx₀⊂U, radicale fisico di G. L'internalità di ℓ dà ℓ(x)=0. Se β(x)=0, da G(e,x)=0 e a₃(e)=b₃(e)=0 segue H(e,x)=0: questo è il covettore della media, con coefficiente Γ_f+Γ_g λ²≠0, quindi x ha entrambe le medie zero. Le sue coordinate raw centrate sono necessariamente `(s p, r q)`: in ogni blocco la forma ℓ è a scala Jp o Jq, e il kernel in dimensione 2 è la retta p o q. Dalla riga G(ν,x)=0 segue `Γ_f ab·s + Γ_g cd·r=0` (la parte quadratica di H sullo stesso blocco è −Γ ab). Nei casi Hessiani nonzero, β(x)=0 impone `ab·s=cd·r` dalla riga sopra. Nel caso Hessiano zero entrambi ab,cd sono già zero. In ogni caso `ab·s=cd·r=0`: ogni blocco di x nonzero è una **retta Fourier pura**.

Quindi H(x,x)=0, e G(x,x)=0 impone a₃(x)b₃(x)=0. Su ℓ=0 entrambe le restrizioni a₃,b₃ sono proporzionali a una medesima forma, poiché generano il piano contenente ℓ. Se x∈N entrambi valgono zero, e il termine terza ordinaria dà derivata nulla su x². Se x∉N, uno fra a₃,b₃ deve essere proporzionale a ℓ e la derivata del termine di terza ordinaria su x² è a scala ℓ. La parte tangente dà derivata nulla perché β(x)=0. Si conclude che la derivata raw F su x² è proporzionale a ℓ in U.

Ma in qualunque blocco puro nonzero di x, tale derivata ha vettore proporzionale alla **retta Fourier opposta**, le coordinate quadrate di sp o rq. ℓ in quel blocco ha direzione Jp o Jq, ossia la retta Fourier del blocco stesso (non l'opposta). Anche la normale a U nell'iperpiano raw ha in quel blocco direzione Jp o Jq, quindi equiparare le forme soltanto in U non può cancellare la discrepanza. La normale di bilancio raw è costante a blocchi e non cambia questa conclusione sulle parti centrate. Contraddizione. Si è quindi ottenuto **β|X≠0** obbligatorio, oltre alle due carte Hessiane sopra, per l'unico profilo raw 4D singolare che resta. Nessuna conclusione per la carta non singolare o per rank22 globale.
