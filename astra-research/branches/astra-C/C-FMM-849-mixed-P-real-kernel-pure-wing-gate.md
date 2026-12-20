# C849 · Misto grande P reale: kernel cieco a v forza un'ordinaria puramente esterna

Prosegue C848, indipendentemente da W e J salvo quando specificato. Uso forme f,g,v reali e Fourier u,w coniugate sulle entrate reali, il pairing reale di sl₂ è di segnatura (2,1). Le due ali sono iniettive (C833), K,L piani (C825).

## Se v|K=0

La cubica \(u^3+\bar u^3=0\) su K forza u a valori su una singola retta reale a fase fissa; non può annullarsi tutta su K perché il margine H(K,.) è rank2. Su K il Gram fisico è \(-2|u|^2\), semidefinito negativo rank1. La proiezione K→R non può avere rank2: un piano reale contenente un vettore di norma negativa ha un complemento ortogonale positivo, incompatibile con questa restrizione. Dunque la proiezione ha rank1 e \(K\cap X\) contiene x₀≠0. Su tale x₀ u=w=v=0; \(\beta_P(x_0,\cdot)=H(x_0,\cdot)=f(x_0)v\) forza \(f(x_0)\ne0\) e **v puro Y***. In particolare v uccide V=R+X.

Le b P-only annullano x₀: \(S_P(\cdot,x_0)=-g(x_0)v\) è puro Y* e tutte le a P-only sono indipendenti modulo Y*, che è la famiglia a delle due Q-active. Anche le a P-only annullano x₀ (perché x₀∈K). Per d,d'∈V il momento T(x₀,d,d') è zero, e lo sono le raw (tripla spenta in x₀, binaria con v su V zero) e Q-active (a su V zero). Quindi
\[
 \sum_i g_i(x_0) a_i|V\otimes b_i|V=0.
\]
L'indipendenza delle a su V dà \(g_i(x_0)b_i|V=0\) individualmente. Se nessuna b P-only fosse pura Y*, tutti i g_i(x₀) sarebbero zero, e la frontiera positiva \(T(r,x_0,y)=y r x_0\) sarebbe soltanto \(f(x_0)v(y)g(r)\), rank1 contro 2. Quindi **almeno una b P-only è pura Y***. Il duale: v|L=0 forza v puro X* e almeno una a P-only pura X*. Non possono succedere entrambi (anche C826).

**Esclusioni a grafico:** se \(D_0\cap(X+Y)=0\) e \(\operatorname{row}S_P\cap\operatorname{ann}(X)=\beta_P(D_0,\cdot)\), quest'ultimo spazio non può contenere alcuna forma nonzero puramente Y* (forzerebbe d₀_R=0). Quindi v|K≠0, dualmente v|L≠0 se la colonna è saturata. Questo avviene per W4/J2 a grafico (rank S_P=5 e le proiezioni esterne hanno rango 2 perché i due slot Q misti hanno famiglie indipendenti pure su X,Y); per W5/J0 a grafico (rank S_P=3, ranghi esterni entrambi 1, dim D₀=2); anche per W5/J1 a grafico con ranghi esterni saturi entrambi 2. Non per tutte W5/J2.

## Normale reale se v|K≠0 (dato per ripartenza)

Scegli coordinate reali h,v su K con u=a v+i h,w=a v−i h, dopo una fase cubica, a reale. Poni \(f+g=\rho h+\theta v,\ f-g=4\sqrt3 a\,h+\sigma v\). Cubica zero e skew zero danno
\[
 \rho^2=4(6a-1)(2a+1),\quad
 \rho\theta=4\sqrt3 a\,\sigma,\quad
 \theta^2-\sigma^2=-(2a+1)^2(4a-1)/3.
\]
Quindi a≤−1/2 o a≥1/6. Fuori a=1/4 le equazioni impongono \(\theta=\pm2a(2a+1)\), inclusi i due estremi per sostituzione diretta. Il Gram fisico è \(-2h^2+\rho hv+(1/2-2a^2+\theta)v^2\), determinante \(-4a(2a+1)-2\theta\). Se è rank1 negativo, la proiezione R è una retta e K ha una direzione pura X. Nel caso a=1/4 il Gram deve avere det≤0 perché non può essere definito negativo su un piano di sl₂ reale. Queste sono solo forme normali, non chiusure di tutte le carte reali.
