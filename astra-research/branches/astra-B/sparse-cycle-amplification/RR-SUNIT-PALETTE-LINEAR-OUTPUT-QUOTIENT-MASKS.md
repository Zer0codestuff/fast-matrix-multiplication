# Transfer: linear output quotients of field-product incidence masks

A scope corollary of the binary S-unit output-linear theorem. Fix any
\(\gamma>0\), let \(K=\mathbb F_{2^m}\), and let
\(L:K\twoheadrightarrow W\) be any onto binary linear map of rank
\(r\ge\gamma m\) (the map and r may vary with m). Physical labels are
\((a,b)\in K\times W\) and \((x,y)\in K\times W\), with requested
entries precisely \(y=L(ax)+b\). There are
\(E=2^{2m+r}\) independent outputs. Taking the same binary S-unit
theorem with a suitably larger fixed F depending on \(\gamma\), the
mask admits \(O(E)\) total scalar operations and \(E(1+O(Q^{-\eta}))\)
ordered paired products at polynomial width \(w\le Q^\alpha\), over
all data rings, every sufficiently large m. This is a geometric
transfer only; it is not a theorem for every graph of the resulting
density, nor for arbitrary bilinear maps.

Let \(A,X,C\subseteq K\) be the evaluated local function spaces of
the binary proof (with \(AX\subseteq C\)). Their dimensions remain
\(\Theta(g)\). Choose F large enough that \(\dim C<r\). Some
\(\lambda\in K^\times\) makes \(L\) injective on \(\lambda C\):
for any nonzero \(c\in C\), at most a fraction
\((2^{m-r}-1)/(2^m-1)\) of the scalings have \(L(\lambda c)=0\).
The union bound over nonzero c is strictly less than 1. Hence
\(C'=L(\lambda C)\subset W\) is linearly identical to C and
the bilinear local map
\[
  \lambda A\times X\longrightarrow C',\qquad
  (\lambda a,x)\longmapsto L(\lambda ax)
\]
is the same literal bilinear map, up to three fixed coordinate
identifications. In particular every matching, ordered bank
fiber, input map and decoder from the original **local** template
transfers without a changed rank, product order or offset
address (the output residual identifies via \(C\simeq C'\)).

For completeness choose representatives \(a_0,x_0,\xi_0\) of
\(K/\lambda A,K/X,W/C'\). In the tile write local labels
\(\alpha\in\lambda A,x'\in X,\beta,\upsilon\in C'\), and set
\[
  a=a_0+\alpha,\qquad b=\xi_0+\beta-L(\alpha x_0),\qquad
  x=x_0+x',\qquad y=\xi_0+\upsilon+L(a_0x_0+a_0x').
\]
The exact residual is \(y-b-L(ax)=\upsilon-\beta-L(\alpha x')\).
For a requested physical edge its two endpoint first-coordinates
uniquely choose their cosets, and \(b+L(\alpha x_0)\) uniquely
chooses the intercept coset. Thus each wanted output belongs to
exactly one tile. For the common log size \(q\) there are
\(I=2^{2m+r-q}\) tiles. The thin cutoff is now
\(q-q^2/(2m+r)\) instead of \(q-q^2/(3m)\), while the fixed
positive margin \(\Omega(g)\) and uniform compact-aspect condition
are preserved by altering the fixed F. Consequently the three
fixed-linear calls and all paid products cost the stated amounts.
No thin rank bound on the **original complete dense area** is used.

For nonzero kernel L, these graphs need not be affine planes or
\(C_4\)-free: for distinct slopes \(a,a'\), common abscissae are
solutions of \(L((a-a')x)=b'-b\) and have cardinality \(2^{m-r}\).
The result therefore includes a different structural family,
without pretending to handle arbitrary masks at that density.
The proof also transfers over any fixed odd p if the separately
audited odd S-unit core is accepted. No publication.
