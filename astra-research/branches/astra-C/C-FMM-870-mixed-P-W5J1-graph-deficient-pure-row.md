# C870 · J1 grafico singolare: una pura Y ordinaria è obbligata, ma non è l'asse Q-only

Contesto C867–C868. Dopo eventuale dualità, l'unico asse Q-only puro è \(x_0\in X\) con \(M(x_0)=f_0e_f\), \(f_0\ne0\), e \(a_{\rm P}|R\) piena, \(b_{\rm P}|R\) di rango 2. Pongo \(V=R+X\).

## Miglioramento del trasferimento di maschera: basta che b_P|V sia piena

In C868 la base b_P|R era un modo sufficiente di ottenere due proprietà: b_P indipendenti su V e nessuna pura Y nello span delle b_P. Ma queste due proprietà sono equivalenti fra loro, e la conseguenza \(e_g\notin M(X)\) richiede soltanto l'assenza di pura Y: un x∈X puro g farebbe \(S_0(x,\cdot)=\beta_P(x,\cdot)\) pura Y nonzero. Quindi lo stesso argomento funziona se b_P|V è piena:
- α e γ dal momento ripetuto e dal bilineare su V non richiedono b_P|R piena, solo indipendenza su V e a_P|V piena (C825). Se α fosse nulla, il v scompare su V e le tre γ sono zero per indipendenza su V, e il forward rank2 cade. I Borel si ricavano dal rank2, quindi la normale visibile su R è effettivamente nonzero.
- La maschera uno su V ha \(b_1|V=-f_0v|V\) nonzero e l'analisi di C858 ammette già tanto Borel distinti quanto coincidenti. Quando si ottiene v|X=0, v|R è nonzero perché b₁|V nonzero. I passi del sollevamento puro-g usano l'esclusione \(e_g\notin M(X)\) e iniettività su X, non una base b_P|R.
- Maschera due: se la normale vede X, l'iniezione raw su V₀ segue da G piena e iniettività su X come C868. Se la normale annulla X, \(b_1+b_2\) non è proporzionale a \(b_3\) su V, perciò v resta attivo su V₀; gli altri requisiti di C840/C841 sono ottenuti da C838 su V e dalle due famiglie indipendenti su V, non sulla sola R.

Ne segue che **b_P|V ha rango esattamente due** nella carta grafica singolare rimasta: al più2 per l'esclusione; almeno2 già da b_P|R. Quindi \(\operatorname{span}(b_{\rm P})\cap Y^*\) è una retta \(\ell\).

## La pura Y non può essere l'asse Q-only

La riga P in \(x_0\), su tutto D, è
\[
       S_0(x_0,\cdot)=\beta_P(x_0,\cdot)-f_0 v,\qquad
       \beta_P(x_0,\cdot)\parallel\alpha_5 .
\]
Se \(\ell=\mathbb R\alpha_5\), allora \(v\in\operatorname{span}(b_{\rm P})\), e v annulla L. C849 duale obbliga almeno una a P-only puramente X*, incompatibile con a_P|R piena. Quindi \(\ell\ne\mathbb R\alpha_5\). Il momento \(T(x_0,x_0,z)=0\) separa ancora l'unico Q-only dai tre b_P e implica \(g_5(x_0)=0\) e \(\alpha_i g_i(x_0)=0\) per ogni P-only (b_P sono indipendenti su tutto D). La relazione lineare unica su V rimane però attiva nelle altre slice; non si applica quindi la conclusione di maschera di C838 nel residuo.

Anche qui α non può essere interamente nulla: altrimenti v|V=0 dal medesimo margine; nel momento \(T(x_0,V,V)=0\) segue \(\sum_i\gamma_i a_i\otimes b_i=0\) su V². Poiché a_P|V sono indipendenti, ogni γ nonzero deve stare in uno slot con \(b_i|V=0\). Questi slot non contribuiscono al forward \(T(r,x_0,y)\): α tutte zero, e \(b_i(r)=0\) per γ nonzero, mentre b_i(x₀)=0 già noto. Rimane il solo raw rank1 \(f_0v(y)g(r)\), contro rank2 fisico. Rimane quindi una maschera nonvuota con una sola relazione di b su V, e \(\ell\) pura Y distinta da α₅. Nessuna chiusura del rank22 globale.
