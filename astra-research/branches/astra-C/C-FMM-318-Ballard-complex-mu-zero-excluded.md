# C-FMM-318 · In C187 la possibilità μ₁=μ₂=0 esclusa anche sui complessi
 
Continua C295/C298. Sotto le ipotesi 7+1 tutte genuine/attive e una sola orbita multi-traccia, l'eccezione deve corrispondere al proiettore P di rango2. Se entrambe le due orbite Q sono pure su Q in F, il caso è ora **chiuso anche su ℂ**.
 
Il piano U delle deviazioni è confinato da un solo lato della slice P (C218, il caso nel supporto comune è già incompatibile algebricamente). C220 riduce a g=1/(3γ) o g=0. Nel primo tipo C293/C294 funziona algebricamente anche su ℂ. Nel secondo, la forma normale C298 porta F_R a diag(√−3/2,−√−3/2) e u_R a uno di 0,E12,E21, con ℓ=(1,e) o ℓ=(0,1).
 
- **u_R=0:** nella carta generale, tre righe del sistema lineare rilassato sommano esattamente all'identità 0=1; certificato indipendente C302. Lascia solo il punto e=0 e la carta ℓ=(0,1) se si considerano tutti i denominatori.
- **u_R=E12/E21:** dopo la soluzione lineare nel rilassamento di tutte le coppie Q, **due** entrate dei commutatori in ciascun caso forniscono esattamente 1. I pivot del sistema affine hanno determinanti ±1283918464548864 e⁶ oppure 641959232274432√3 i e⁶ (segni e basi dettagliati in C313); unica radice eccezionale della carta e=0. L'audit C313 ricostruisce le matrici dagli input e verifica tali identità su un sistema di righe pivot indipendenti.
- Le tre scelte u_R e le due specializzazioni ℓ=(1,0),(0,1) danno sei certificati distinti, tutti ricostruiti indipendentemente in C304, con una o due entrate di commutatore o identità puramente lineari.
 
Resta, di C187 sui complessi, solo esattamente una μ nonzero; le carte simboliche C312 la trattano al di fuori di un insieme finito di valori, ancora in audit. Le altre firme 7+1 e il rank22 globale restano estranei.
