# C725 · Doppia tripla P singolare raw 4D: tutti i pesi uguali impossibili, anche con una sola ala

Contesto della sola carta rimasta C724, due triple raw piene, λ=1 quindi Γ_f=Γ_g=1 e punto singolare obbligatorio z=e. Il caso Hessiana piatta è già escluso (C724). Fornisco una contraddizione anche per **tutta** la carta Hessiana nonpiatta.

Sia ν centrata nel radicale, con coordinate Fourier (a,b) e (c,d). Pongo A=ab e B=cd: C714 dà A≠B. Scambiando le due triple se occorre, assumo A≠0. Dunque a,b≠0; c può essere reso nonzero scambiando simultaneamente i modi Fourier + e − nei due blocchi (c,d non sono entrambi nulli e il segno globale di Ω non importa). In U, scelgo coordinate (m,x,y,s) con i blocchi centrati

```
f_+ = a x,     f_- = b x + s/a,
g_+ = c y,     g_- = d y − s/c,
```

le medie m e −m. È possibile proprio perché la normale di U sulla parte centrata è Ω(ν,·), cioè `a f_-−b f_+ + c g_-−d g_+=0` a scala. Il radicale N è `s=0, x=y`. Scrivo w=x−y, `D=A−B≠0`. La cubica raw F è `F₃ −3m Q`, dove

```
F₃=f_+³+f_-³+g_+³+g_-³,
Q= A x² − B y² + (x+y)s.
```

La retta β del cubico tangente è la riga Hessiana su ν a e, ossia `β∥b₀=A x−B y+s`. Inoltre a₃,b₃ generano span(s,w) e non vedono m, così come β. Confrontando i coefficienti di m nell'identità `F∈β²·U*+a₃b₃·U*`, si forza `a₃b₃∝(A w+s)(B w+s)`. Infatti

```
b₀² − D Q = (A w+s)(B w+s),
```

e l'eliminazione dei termini x lungo N fissa il coefficiente di b₀²; la differenza esplicita, nonzero e senza componente lungo N, è l'unico candidato per a₃b₃. In dettaglio, sulla retta s=w=0 si ha b₀=D x, Q=D x²; dunque il coefficiente di b₀² nella decomposizione di Q è 1/D. Non si dividono né B né A+B.

Ora poni m=0 e imponi il primo fattore `s=−A(x−y)`. Il cubico F₃ su questo piano dovrebbe essere divisibile per `b₀²=D²y²`, perché il termine a₃b₃ è morto. Ma qui

```
F₃ = a³ x³ + (b³+c³)y³ + [(A/c)x + (d−A/c)y]³.
```

Il coefficiente di x² y è `3(A/c)² (B−A)/c`, **nonzero** (A,c,D tutti nonzero). Contraddizione indipendentemente dal coefficiente x³. Quindi λ=1 impossibile anche se **solo un'ala** è spenta e l'immagine raw unilaterale ha dimensione4. Il duale su Y è identico. Restano λ≠1 al suo punto visibile, eventuali immagini raw inferiori e le carte completamente non singolari; nessuna affermazione globale rank22.
