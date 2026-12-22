# C1028. A sharp quintic positive control on the one-operator envelope

Private result demonstrating exactly where the quartic envelope barrier stops, without a new rank record. Over the algebraic closure of every characteristic, width two (ordinary 2×2 square multiplication) has a literal single polynomial-multiplication tape on seven separable evaluation nodes whose four-dimensional short envelope lies in degree ≤5. At hidden dimension r=7 this degree threshold is **optimal** by C1026/C1027: no degree-at-most-four envelope can realize the width-two tensor with fewer than eight states. In the positive control the nodes can all be nonzero, and the degree-five envelope is genuinely not a four-of-six monomial envelope (the shifted argument is exact with invertible J).

The sole algorithmic ingredient is [Strassen's classical seven-term formula, DOI 10.1007/BF02165411](https://doi.org/10.1007/BF02165411). In the standard sign convention its short factors, for the four entries a,b,c,d, are
\[
  a+d,\ c+d,\ a,\ d,\ a+b,\ c-a,\ b-d .
\]
They have a full-support linear relation \((1,1,-2-v,-2-v,v,-1,-v)\) for any v with \(v(2+v)\ne0\); take v=1 except in characteristic 3, where v=-1 works. Choose seven distinct nonzero nodes \(z_i\) and put \(p(z)=\prod_i(z-z_i)\). Multiply short factor i by \(s_i=p'(z_i)\mu_i\), where \(\mu_i\) is the corresponding relation coefficient, then divide its right or output factor by \(s_i\). The interpolation polynomial for A is
\[
                  f_A(z)=\sum_i \mu_i A_i\, \frac{p(z)}{z-z_i}.
\]
It evaluates to \(s_i A_i\) and its degree-six coefficient is zero by the relation. Four short input directions remain independent by evaluation. Realize the actual multiplication as one scalar group algebra \(k[z]/p\) product, diagonal on the seven evaluation nodes, with arbitrary right input interpolation and output routing given by the same seven factors. This proves an exact degree-five envelope, not a smaller tape than Strassen's.

The same interpolation observation applies to any r-term algorithm whose short factors have a full-support dependency (no coordinate coloop over an infinite field): the degree-r−2 coefficient cap follows by a single scaling relation. It does not show that the coefficient code has any further Reed–Solomon structure or that r can itself be decreased.

Exact all-64 Brent replay on each of F8, F9 and F11 passed; the files record the impulse coefficients of each short interpolation polynomial. The geometric statement involves field extensions when the small defining field does not have seven distinct nonzero nodes; no claim that seven such nodes lie in F2/F3, or of a representation with seven-state separable diagonal operator over those fields themselves.
