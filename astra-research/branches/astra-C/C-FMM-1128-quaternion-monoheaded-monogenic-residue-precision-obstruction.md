# C1128. A strict precision barrier in the all-monoheaded distinct-lens chart

For an all-monoheaded characteristic-two division quaternion seven-term formal approximation with **seven distinct first-splitting levels**, use \(d>0\) for common first splitting depth, \(r>0\) for the common normalized transverse slope depth, and \(m>0\) for the actual error order against division multiplication. The C1116 cubic frame has maximum scalar pole \(P=2r+4d\). In this chart one has the strict unconditional necessary condition
\[
                        m < r+2d=P/2 .
\]
If the exact scaled division tensor is independently known integral, this tightens to \(m<r+d\). The unconditional part permits arbitrary pre-centring shifts/spills, unlike the narrower fixed-axis C1118. It does not exclude arbitrary lower-precision arcs in this chart or other lens profiles.

## 1. An integral isotope of a noncommutative associative division algebra cannot have a monogenic residue isotope

Let \(O=K[[\varepsilon]], L=K((\varepsilon))\). Suppose a regular trilinear/bilinear tensor over \(O\) is, over \(L\), isotopic to multiplication in a finite-dimensional noncommutative associative algebra \(D_L\), and its residue is isotopic to a **unital monogenic commutative algebra** \(A\) of the same dimension. This is impossible if \(D_L\) is a division algebra (the formula works more generally with the indicated units). Identify the residue bilinear tensor with multiplication in \(A\) via residue gauge maps lifted to \(O\). Lift both unit inputs of \(A\) arbitrarily. Their two slice maps \(L_1(x)=T(x,y_0)\), \(L_2(y)=T(x_0,y)\) are invertible integrally by their residue matrices. Transport to the common output module with
\[
                 X\star Y=T(L_1^{-1}X,L_2^{-1}Y).
\]
Its residue is exactly multiplication in \(A\). Over the fraction field, write \(T(x,y)=S(A_1(x)A_2(y))\) and \(c=A_1(x_0),e=A_2(y_0)\) both nonzero. Then
\[
 X\star Y=S\!\left(S^{-1}(X)e^{-1}c^{-1}S^{-1}(Y)\right),
\]
which is associative and isomorphic to \(D_L\) via a fixed invertible multiplication. Associativity also holds over \(O\) by injection into \(L\), and the transported unit is integral (it is \(T(x_0,y_0)\)). Lift a generator of \(A\). Its powers \(1,z,\ldots,z^{\dim A-1}\) generate the whole free \(O\)-module by the residue basis and Nakayama, so the integral algebra, and hence its fraction field, is commutative. Contradiction.

## 2. The actual scaled residue remains monogenic even with the highest few corner corrections

By C1116 the genuine approximating tape, after regular field/flag choices and row scalings \((0,d,r+d,r+2d)\) in each role, and multiplication by \(\varepsilon^{2r+4d}\), is integral with residue the common cubic evaluation code and Lagrange weights. That residue tensor in the degree basis \(1,t,t^2,t^3\) is the sequence of moments \(\mu_{i+j+k}\) with \(\mu_0=\cdots=\mu_5=0,\ \mu_6\ne0\). Reverse the basis degrees: the trilinear form is \(\lambda(abc)\) for \(A=K[z]/z^4\), where \(\lambda(z^3)=\mu_6\ne0\) and the other moments specify \(\lambda(1),\lambda(z),\lambda(z^2)\). The pairing \(\lambda(ab)\) is nondegenerate, so this is a tensor isotopic to multiplication in that monogenic algebra. Basis reversal preserves the interpretation that the highest scaled direction is residue degree zero and the next highest, degree one.

Now apply **the same** regular changes and scalings to the exact division tensor. Regular changes preserve the original error order \(m\). Since the maximum scaling deficit is \(3(r+2d)-(2r+4d)=r+2d\), the unconditional comparisons are:
- if \(m>r+2d\) the scaled division tensor is integral with exactly the same residue;
- if \(m=r+2d\) only the all-highest (degree-zero/zero/zero in reversed order) entry can change its residue, and the scaled division tensor is still integral.

Either case is impossible by §1: the one-corner change is just changing \(\lambda(1)\), leaving the residue pairing nondegenerate and monogenic. Therefore the **unconditional result of this note is \(m<r+2d=P/2\)** (equivalently \(P\ge2m+2\) for integer valuations). No stronger \(m<r+d\) conclusion is inferred from the diagonal scaling alone.

There is a useful conditional improvement: **if the exact scaled division tensor is independently known integral**, then \(m\ge r+d\) permits residue changes only in total reversed degree at most one (all three highest, or exactly one next-highest). These arbitrary oriented changes stay in the same monogenic isotope. They can be removed by independent triangular maps \(z\mapsto z+c_a z^3\) in each role (altering only that role's occurrence of \(z\) when the other two arguments are units), and a unit shift \(1\mapsto1+c z^3\) in one role (altering only the all-unit entry). The value \(\lambda(z^3)\ne0\) controls all four corrections. Under that independent regularity hypothesis §1 therefore does give \(m<r+d\).

The highest corner is exactly where all-high spills and approximation error may matter; the distinction between the unconditional pole/error barrier and the conditional stronger inequality is substantive.
