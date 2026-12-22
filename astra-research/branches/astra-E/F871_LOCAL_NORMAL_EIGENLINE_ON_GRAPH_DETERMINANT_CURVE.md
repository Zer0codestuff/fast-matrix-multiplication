# F871. Local normal eigenline on the graph determinant curve (the next gluing target)

Private analytic bridge towards F870, not a proof of global gluing or a rank lower. Over the horizontal field of the parameter, suppose the projected graph is rank-one modulo its denominator f with a smooth determinant curve F=(f=0). This includes F869's graph control, locally. Near every point where the saturation of the image line and the corresponding source line are bundles, independent integral bases put the graph in the form C=(s/f)E11 after subtracting a regular graph (s relatively prime to f). This follows by reducing its numerator modulo f, trivializing the two rank-one factor lines, and absorbing the matrix divisible by f as a regular shear. Assume the actual native monic z-action is represented by an integral block matrix N and preserves M=graph(C). Then its right block N22 preserves the saturated image line on F, and the eigenvalue on that line gives the actual generic term-center z-coordinate along the divisor s=0 on F. Thus locally these centers DO lie on a regular normal lift of the determinant curve, not just on arbitrary pointwise projected locations.

## Exact local computation

Write N=(Nij) in graph input/output width halves. The identity of invariant graphs is

    N21+N22 C=C N11+C N12 C.

Let u=e1 on the output half and v=e1 on the input half. For any non-u row of the first column, the right side is zero; hence f divides (N22)_{j1} for j!=1 because s is a nonzerodivisor modulo f. Thus N22 acts on the saturated image line k u on F by the regular scalar λ=(N22)11|F. Similarly the first row in other columns forces the corresponding left annihilator condition. For the (1,1) entry, after multiplying f² and using coprimality, f divides (N12)11. The coefficient quotient projected onto its output coordinates has normal action

    N_Q=N22−C N12.

On the first column this is integral (the potentially meromorphic (1,1) correction is divisible by s), and modulo f and s it gives exactly λ on u. In the exact graph module C'=B^(p')/im D, B=S/f, the horizontal finite torsion from s is the image of the saturated u-line modulo its s submodule. Hence the action of z on the finite Ext center module via relative duality is λ at its horizontal points. This last assertion uses the actual z-module quotient/duality of F802; the regular-column calculation is enough without claiming N_Q preserves an arbitrary entire free ambient quotient across the pole. Equivalently one can take the inverse local graph, obtaining the same center coordinate with the source scalar λ'= (N11)11|F; the (1,1) Riccati identity gives λ−λ' divisible by s modulo f.

## What this would give with global native compatibility

If the determinant curve is smooth horizontal of type (4,4) and the two scalar functions in the actual native normal charts glue as sections of the same O_F(2,2), then they agree since their difference vanishes at all 24 distinct centers but the line bundle has degree 16. In particular that common section lifts from H⁰(D,O(2,2)) by the exact sequence with O_D(-2,-2). If the local normal lift z=λ also glues under the ambient z-dependent transition law to a flat ambient curve with special Γ, F870 excludes the arc at ANY pole order.

Those gluing hypotheses are not automatic: the local x,y projections from P³ differ by terms involving z, and the native spectral matrix is only defined in a Schur chart. A regular ambient-coordinate graph shear used to normalize C changes the local entries of N, and the local determinant denominator can change with the chosen coefficient-plane projection. Showing that the scalar local eigenline is a coordinate-independent rank-one module support of the actual total term-image family is the unresolved part. A model that controls only abstract graph sections over D_R does not justify this step.
