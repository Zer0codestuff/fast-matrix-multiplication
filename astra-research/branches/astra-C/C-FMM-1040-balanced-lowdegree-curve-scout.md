# C1040. Balanced masked-five curve defects: degree one eliminated, degree two collapses to a triple line

Continue only balanced C1039. Let \(Z=(u,v)\) be the C1039 effective cycle of \(\mathscr P=I_\ell(1)/J\), \(z=u+v\), and \(C\subset P^3\) the subscheme with ideal \(J(-1)\subset O\). It contains \(\ell\), and its degree is \(z+1\); allow embedded/isolated zero-dimensional parts. Put \(\xi=\chi(\mathscr P(-1))=\chi(O_C)-1\). With \(c_1(E_L)=(a,b)\), \(a+b=4-z\). The precise left normalized second Chern character is
\[
 \operatorname{ch}_2(E_L)=-3b-\xi.
\]
Indeed the left pushforward loses exactly \([\mathscr P]\) relative to the would-be F747 class after the pure scalar subtraction. The two losses are \(\operatorname{ch}_2(i_*E_L(3,0)): z\) and \(\operatorname{ch}_3(i_*E_L(3,0)):\operatorname{ch}_3(\mathscr P)=\xi-z\), because a dimension-one sheaf of degree z on \(P^3\) has \(\chi(-1)=z+\operatorname{ch}_3\). GRR therefore gives the stated equality, including zero-dimensional contributions. C1039 and F747 positivity leave
\[
 b(a-3)\ge \xi,\qquad
 a_R(b_R-3)\ge (1-\delta)q,\qquad
 (a_R,b_R)=(a+u,b+v)+(1-\delta)[\ell],
\]
where \(q\ge0\) is the finite right scalar quotient length if \(\delta=0\).

### 1. Genus comparison applies to arbitrary field and nonreduced curves

For degree \(d\) projective curve-schemes with embedded/isolated points allowed, \(1-\chi(O_C)\le(d-1)(d-2)/2\). One elementary proof: pass to an algebraically closed field and cut by a linear form avoiding every associated point, so it is a nonzerodivisor on the saturated coordinate ring. Its finite hyperplane section of length \(d\) has homogeneous Hilbert function ≥\(\min(n+1,d)\): take a nonzerodivisor linear form on its saturated ring; the Hilbert function increases strictly until stable, since equality at one adjacent pair makes the graded artinian quotient vanish in all higher degrees. The difference of the original Hilbert function dominates this section Hilbert function even if the hyperplane ideal needs further saturation. Summing from zero and reading the eventual Hilbert polynomial proves the inequality. Equality forces \(H_C(1)=3\) for \(d\ge2\) by nonnegativity term by term, hence planarity; no smoothness assumption. Compare the original general curve statements of Hartshorne–Lella–Schlesinger https://arxiv.org/abs/1207.4588. In our notation \(\xi\ge-\binom{z}{2}\).

### 2. Degree-one exclusion

For \(z=1\), left \(a+b=3\), \(\xi\ge0\). Positivity forces \(b=0\) or \(a\ge3\), both giving \((a,b)=(3,0)\). Now \(a_R\ge3\) and \(b_R\le z+1=2\), impossible. Together with C1039 this removes \(z\le1\) fully inside the balanced branch.

### 3. Degree two, precise possible shape

For \(z=2\), \(\xi\ge-1\) and \(a+b=2\). The choices with \(b=1,2\) give \(b(a-3)\le-2\), so \((a,b)=(2,0)\), and \(-1\le\xi\le0\). Right \(a_R\ge2\), \(b_R\ge3\), but \(b_R\le3\). Hence necessarily \(\delta=0,\ q=0,\ (u,v)=(0,2)\) and the spectator ruling must be \([\ell]=(0,1)\). This latter is indeed the orientation when one uses F747's \(L=O_D(3,0)\): the varying coordinate of \(\ell=\mathbf P(a,b)\) is the physical output-short coordinate, which indexes the first \(P^1\) by the left wedge-cokernel character. (For the opposite orientation there would be no survivor.)

The total cycle \(C\) is three rulings of a single type, comprises \(\ell\), and has \(\chi(O_C)=0\) or 1. Distinct lines in that ruling are disjoint, so if at least two support lines occur, split their disjoint curve parts. A degree-one component has \(\chi\ge1\); a degree-two component also has \(\chi\ge1\), by §1, and isolated or embedded points only increase \(\chi\). Thus total chi would be at least2. Therefore \(C\)'s entire one-dimensional cycle is the **triple line on the original ℓ**. Degree-three curves need not be plane for chi1 (e.g. the first infinitesimal neighborhood of a line), so this is not an exclusion.

In this surviving profile \(c_1(E_R)=(2,3)\), \(\operatorname{ch}_2(E_R)=-6\). Its quotient kernel-dual on \(D\) must have \(c_2=0\) and no finite reflexive defect (kernel-dual positivity). Moreover it splits \(O\oplus O(2,3)\): saturate a generically generating nonzero section, and use the exact \(c_2\) formula as in F747. Both determinant classes are effective, their intersection is zero, and their sum has both coordinates positive; consequently one of the classes is zero, zero-dimensional defect is zero, and the extension splits because \(H^1(O(2,3))=H^1(O(-2,-3))=0\). Thus the right rank-two kernel has one constant output coordinate and a degree-(2,3) column in the remaining three coordinates. By the local length identity (C1039), its divisor of common factors has multiplicity exactly 3 along \(\ell\): at least \(2+1\), and there is no further budget in the second coordinate of \(c_1(E_R)\). This makes its visible remaining column a pure degree-two pencil in the first ruler after removing that divisor, including possibly a gcd in the first-ruler variable. The left degree-3/4 defect cases and non-balanced rank allocations are open.
