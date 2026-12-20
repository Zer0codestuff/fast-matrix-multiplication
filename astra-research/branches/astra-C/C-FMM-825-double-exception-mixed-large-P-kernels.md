# C825 · Ultima nuova carta: tripla+binaria entrambe sul grande P, kernel piani

Firma p7 F2 split h_out=1, due eccezioni miste ripetute P, cubo singleton Q. Il cubo Q è puro, quindi K=ker a_ord⊂R+X e L=ker b_ord⊂R+Y. Entrambi hanno dim≥2. Normalizza la tripla di peso 2 con Fourier u,w e media −v/2 (v è la gamba inattiva binaria, bilancio P²), e f,g binarie attive normalizzate. Allora
```
H_P=2ω u⊗w+2ω² w⊗u+v²/2+f⊗v+v⊗g,
C_raw=2(u³+w³)+3vuw−v³/4+3 f v g.
```
Su K la cubica vera è zero (sl₂ più un'ala solo X), anche la cubica ordinaria è zero, e H_P|K² coincide con il Gram della traccia, simmetrico. Inoltre il raw è congiuntamente iniettivo su K, perché β_P(k,·)=H_P(k,·), e β_P è iniettivo a sinistra su R+X.

Se v|K=0, si ha u³+w³=0 su K, dunque u,w proporzionali e H_P(K,·) ha rango≤2 (soltanto una direzione Fourier più v via f). Quindi dim K≤2. Se v|K nonzero, su K∩ker v la stessa cubica dà u,w proporzionali; su K scrivi w=λu+ηv, λ³=−1 (se entrambi annullano la retta/piano, si può scegliere arbitrariamente un tale λ). La simmetria di H_P su K dà
`f−g≡−2(ω−ω²)η u mod v`.
Se f non appartenesse a span(u,v)|K, le due forme f,g avrebbero lo stesso coefficiente nonzero nella direzione indipendente f, e 3 f v g avrebbe termine quadratico in f con coefficiente 3v nonzero; il resto della cubica dipende solo da u,v, contraddizione. Dunque tutte le raw ristrette a K stanno in due dimensioni, e dim K≤2. Duale su L. Entrambi sono quindi piani, e le cinque ordinarie sono indipendenti in a,b. Esattamente due Q-active hanno supporti puri Y,X (da S_Q), e tre P-only. Il numero di Q-active anche P-attive è 0,1,2.

Nella carta v|K≠0, u,v sono una base su K. Scrivi f=A u+B v, g=C u+D v. I vincoli esatti locali sono
`C=A+2(ω−ω²)η, AC=−λ−2λ²η, AD+BC=−η−2λ η², BD=1/12−(2/3)η³`.
Il Gram fisico su K in queste coordinate è
`[[-2λ,A+2ωη],[A+2ωη,1/2+B+D]]`.
Queste normal form permettono di collegare i due kernel e cercare una contraddizione con i momenti fisici in sl₂. Non è stato ancora escluso nessuno dei due nodi grandi misti nel loro complesso.
