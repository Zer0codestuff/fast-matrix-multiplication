# C712 · Doppia tripla P singolare: esclusa la tripla raw che perde rango su P+V

Contesto della sola carta Type I C708/C710 (asse x₀ raw spento, dim raw(V)=4 su C). Dopo fattorizzazione per x₀, E=CP+V/Cx₀ ha dimensione 5 e rango raw totale 5. Qui chiudo il caso in cui una delle due triple raw ha rango <3 su E. Restano entrambe a rango3, con retta comune interna C710, e le carte dim raw(V)≤3.

## Retta di taglio e quattro coordinate

Le due triple hanno ranghi 3 e 2 esatti, con supporti disgiunti, poiché insieme generano E*. Sia f la tripla piena e g la debole. Il suo wedge g è zero. Il vero wedge ha supporto fisico R* (dimensione3 su E), e deve essere la somma del wedge f col wedge della terza ordinaria; il paio collassato è simmetrico e non dà wedge. La somma/ differenza di due 3-forme decomponibili nonproporzionali in 5D è decomponibile solo se i loro supporti covettoriali intersecano in almeno 2D. Infatti le 3-forme corrispondono via volume a bivettori semplici, e due piani disgiunti di bivettori darebbero rango4; un'intersezione dei piani almeno 1D dà intersezione dei loro annihilator almeno 2D. Il caso proporzionale sarebbe P_f=R*, impossibile perché su P le forme f_i valgono 1. Dunque l'intersezione P_f∩R* contiene esattamente il piano Fourier F_f (annullatore di P dentro P_f). In particolare **entrambi i Fourier di f sono puramente interni**. Sullo spazio raw U=V/Cx₀, la bilineare skew di f ha supporto F_f e quella di g è zero. Poiché le due ordinarie accoppiate danno una dyade simmetrica κ β², l'intera skew di H_P su U è a scala a₃∧b₃; quindi a₃,b₃ generano precisamente F_f.

Scindi le quattro coordinate raw di U in `(u,v; m,w)`: u,v i Fourier di f, m la media di f (la media di g è −λm), w la coordinata centrata 1D di g. Sono realmente indipendenti dato il rango raw su V=4. H_P è blocco-diagonale per questa scissione: blocco Fourier f invertibile con nessun misto alla media, e blocco (m,w) diagonale. Il coefficiente di m² è `Γ_f+Γ_g λ²≠0` perché Γ_f+Γ_g=2 e λ=Γ_f/Γ_g≠0.

## Caso β|X=0

Prendi x₁∈X non parallelo a x₀. Su U la sua immagine è nonzero e annulla u,v perché questi sono puramente interni. Annienta anche la riga H_P(x₁,U): il pairing fisico β_P(x₁,V)=0 e la slice ordinaria `κβ²+a₃⊗b₃` muore su x₁. Quindi m(x₁)=0 e la sola coordinata w(x₁) è nonzero con direzione centrata di g isotropa per il bilineare ciclico (il suo coefficiente w² è zero). Un vettore centrato 3D nonzero isotropo per questo pairing è esattamente una delle due rette Fourier: `ab=0` nelle coordinate Fourier a,b. Il suo prodotto di tre coordinate raw è nonzero. Su x₁³ le ordinarie e f muoiono, la vera traccia è zero, ma g dà cubico nonzero. Impossibile.

## Caso β|X≠0

Scegli x₁∈X con β(x₁)≠0, ancora con u(x₁)=v(x₁)=0. Dalla riga di H_P su x₁ si ottiene `H_P(x₁,·)=−κβ(x₁)β(·)` perché a₃ è interno (κ=h/γ≠0). La riga a sinistra sta interamente nel blocco (m,w); quindi anche β giace in questo blocco.

Su U il cubico fisico è identicamente zero. Il cubico di f ha parte `(Γ_f)·(u³+v³ + m³−3muv)`, in coordinate Fourier normali; il cubico di g usa soltanto m,w. Il termine accoppiato ha forma `3 β² u0` (con u0 di C710), perciò non dà bideg (2,1) né (3,0) rispetto a (u,v)/(m,w). Resta il cubico della terza ordinaria `3 a₃ b₃ g₃`. Nel bideg (2,1), essendo a₃ e b₃ indipendenti dentro (u,v) e m una vera coordinata, la cancellazione di `−3Γ_f muv` forza `a₃ b₃` proporzionale al prodotto uv (e la parte debole di g₃ a m). Ora nel bideg (3,0) f dà `Γ_f(u³+v³)` mentre il solo concorrente è divisibile per uv. Impossibile, ad esempio in v=0.

Conclusione: nel doppio P raw(V)=4 con asse raw spento sopravvive esclusivamente una carta a due posti mescolati e **entrambe** triplette raw di rango3 su P+V/Cx₀. La stima è algebrica, su C, e duale per Y. Non è una chiusura del rango22 generale.
