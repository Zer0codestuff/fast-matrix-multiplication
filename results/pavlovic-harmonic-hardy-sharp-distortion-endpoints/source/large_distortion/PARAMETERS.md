# Explicit rational parameters for the transition boundary gap

The existence argument in §B can in fact use \(\alpha=1/1024\), \(c=\alpha^3/100\), \(\mu=c\alpha/4\). Write \(P(x)=P_0+P_1x+P_2x^2\) as in §B. The exact algebra in the fixture verifies
\(P_0<0,\ P_0\ge-3,\ P_1\ge 3\alpha/2,\ P_2>0\), and \(P(31^2)<0<P(33^2)\); hence \(31<r_c<33,\ 1/33<\lambda<1/31\).

At \(R=1024\), by the exact boundary derivative formula,
\[
 Y_+(R)=\int_0^R\left[\frac{2t^2}{(1+t^2)^2}
                      +\frac{c t^2}{1+t^2}\right](1-\lambda t)\,dt .
\]
The integral of the first bracket term without its negative correction is at least \(33/50\) by using the lower endpoint minima on intervals \([1/2,1],[1,2],[2,3]\); this follows also by differentiating \(2t^2/(1+t^2)^2\), which increases until 1 and then decreases. Its negative correction has magnitude at most \(\lambda\log(1+R^2)<147/(10\cdot31)\) using \(\log(1+1024^2)<21\log2<147/10\). The latter logarithm bound follows from \(e^{7/10}>2\) by the first four terms of its positive series. The negative correction of the second bracket term is at most \(c R^2/(2\cdot31)\). These exact rational estimates give \(Y_+(R)>0\).

For \(512\le r\le1024\), \(P(r^2)\ge\alpha r^2\), using the above coefficient inequalities. Thus
\[
  f(r)=\frac{r^3 P(r^2)}{(1+r^2)^2(1+\alpha^2r^2)^2}
    \ge\frac{\alpha r}{16}\ge\frac1{32},\quad
  1-\lambda r\le 1-512/33<-14 .
\]
The already proved nonpositive sign of \(X_+'\) at **all** radii and this bound on \([512,1024]\) give \(X_+(R)\le-224\). At \(0\le r\le r_c\), \(P(r^2)\in[P_0,0]\) by \(P_1,P_2>0\), therefore \(|f(r)|\le 3r^3/(1+r^2)^2\). Since \(1+\lambda r\le2\) here, \(|X_-(r_c)|\le3\log(1+r_c^2)< 3\cdot 11\cdot7/10<24\). Consequently \(X_+(R)<X_-(r_c)\), proving the strict boundary gap with these explicit rational parameters. The derivative-root \(\lambda\) is the inverse square root of the positive root of a specified rational quadratic; no numerical root approximation or search is used.
