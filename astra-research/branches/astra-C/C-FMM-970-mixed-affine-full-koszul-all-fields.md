# C970 — characteristic-\(q\) full Koszul injectivity via tame constant shifts

Local addendum to C-FMM-968-mixed-affine-matched-border-asymptotic.md, SHA 97539926be77b29f93c4b8881d87c6791908eaed170a833d67e8a2d65f89cb22. This removes its one-unit loss in the lower bound for coefficient characteristic equal to the prime index field size \(q\ge3\), and gives a fully injective first Koszul flattening of the indicated \(q+2\)-dimensional projected form in **all** characteristics. No stronger upper or ordinary-rank claim. In C968 notation,
\[
 q^3+q^2-q+1\le \underline R(T_q)\le q^3+q^2
\]
for every coefficient field geometrically. For prime powers of composite degree, nothing new asserted.

Keep the same projection but in coefficient characteristic \(q\) add one uniform generic scalar \(\lambda\) to the design, using
\[
             r_i(y)=y^i+\lambda^i,\qquad i=2,\ldots,q-1 .
\]
This is a fixed projection parameter, distinct from the parameter of the Laurent degeneration. Any equation using differences \(r_i(y+d)-r_i(y+e)\) is unchanged. The entire active permutation analysis, unsheared comparison, and removal of distinct and nonopposite repeats follow unchanged from C968 §§2–4 (also the proof killing all-equal labels once repeats vanish). It remains to kill the opposite pair \(j=-i\).

Let \(X,Y\) be that pair's two function sequences. From the left unsheared comparison \(Y-X\) is constant. The left \(a=1\) equation from C968 §5 is
\[
 D_2(r_i X)(b-\xi_i)=D_2(r_jY)(b+\xi_i).
\]
Assume the homogeneous opposite-pair system has a nonzero solution over \(K(\lambda)\). Work at \(u=1/\lambda=0\) and multiply the two sequences by one common Laurent power of \(u\) so that they are regular and have a nonzero joint reduction there. Since \(i,j\) are distinct chosen integers in \(2,\ldots,q-1\), divide the displayed equation by \(\lambda^{\max(i,j)}\) and specialize. Exactly one summand survives, and it says \(D_2X=0\) or \(D_2Y=0\) for the corresponding reduced sequences. A prime cycle shifted by 2 is transitive, so the reduced sequences are both constants, using the unsheared equation.

The comparison of the two inactive left labels at the active right abscissa \(\xi_j\), also in C968 §5, remains
\[
 [r_i(y)-r_i(y+2)]X_{y+2}+[r_i(y)-r_i(y-2)]Y_y=0 .
\]
The added constant has canceled, so this constraint survives unchanged into the reduction at \(u=0\). For constant sequences it says \(A_i(y)X=A_i(y-2)Y\), with \(A_i(y)=(y+2)^i-y^i\). These two polynomials are independent as functions on \(\mathbf F_q\): both have degree \(i-1\) with leading coefficient \(2i\), but their difference has degree \(i-2\) with nonzero leading coefficient \(4i(i-1)\) since \(2\le i<q\), and evaluation of polynomials of degree \(<q\) is injective. Hence both reduced constants are zero, contradicting normalization. This proves no nonzero solution over \(K(\lambda)\) (or its algebraic closure, by rank of a linear system).

The projected Koszul matrix therefore has full column rank over \(K(\lambda)\); a nonzero maximal minor specializes nonzero off a finite set of \(\lambda\) in the algebraically closed coefficient field. This both proves existence over that field and gives a single \(\lambda\) good for all pairs. The argument does not assume roots of unity of order divisible by coefficient characteristic. Rank per simple term is at most \(q+1\) and the flattened domain has dimension \(q^3(q+2)\), giving \(\lceil q^3(q+2)/(q+1)\rceil=q^3+q^2-q+1\). The earlier finite tests already found full rank without this shift on the displayed small characteristic-\(q\) cases, but those tests are neither used nor claimed to persist universally at \(\lambda=0\).
