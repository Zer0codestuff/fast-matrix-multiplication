# F895. A large smooth torsion component cannot carry the maximal-pole head population

Private extra exclusion usable even when the head curve is reducible. At \(P=2m\) in the full width-eight saturation, use the fixed response on the actual maximum-pole set \(H\), \(h=|H|\). Suppose the short residue heads are all distinct. Let \(C\subset D\) be any smooth integral component of the original shared divisorial torsion of bidegree \((r,s)\) with \(0\le r,s\le2\). Put \(H_C=\{i\in H:p_i\in C\}\) and \(n_C=|H_C|\). Let b be the number of these sites whose first normal value differs from the scalar \(C\)-socle section lifted to a quadric; by F890/F891's two-cluster test, \(b\le4\) (and the same projection budget applies cumulatively to different distinct sites in a union of components).

Then a necessary condition is
\[
                                h-n_C+2b\ge16.
\]
In particular such a component cannot contain 17 or more of the maximal-pole heads. This remains true if other populated components are not contained in Γ; their normal values are not assumed to be sections or to match.

More generally, choose d additional maximal-pole labels outside C such that the quadratic restriction repair is possible on them while preserving the original lifted section on C, AND an integral deformation direction at the residue-field level vanishes on C and those d labels while nonzero at every other retained outside label. Then the inequality strengthens to \(h-n_C-d+2b\ge16\). These hypotheses are literal interpolation / vanishing conditions on the complement system \(H^0(D,O(2-r,2-s))\), since off C the dividing equation is nonzero.

## Proof

As in F891, multiplicity of C does not matter because the generic divisorial width rank loss is one by F885. Its C-socle torsion line gives a normal section on smooth C; \(H^1(O_D(2-r,2-s))=0\) lifts it to one quadratic q. Every mismatch at a distinct site on C occupies a second spectral cluster, so is detected in the generic length-four width projection quotient, giving \(b\le4\).

In the F876 fixed field family first delete all matched labels in \(H_C\) (their rows are identity) and any d additionally repaired outside labels. Choose a quadratic direction e vanishing on C and on the additional repairs and nonzero on the retained outside sites. For d=0 it always exists: divide by the C equation, and use the basepoint-free complementary bidegree to avoid finitely many outside points. On the surviving \(h-n_C+b-d\) labels, the family is \(I-(D-\lambda E)R_{SS}\), where the diagonal E vanishes on exactly the b mismatching C positions and is a unit elsewhere. The kernels of any two distinct scalar parameters have common vectors only on those b positions (subtract the equations; \(E R_{SS}x=0\) confines \(R_{SS}x\) there, and the other equation confines x there). Each has dimension at least eight, so their subspace sum has dimension at least \(16-b\). Comparing dimensions gives the claim.

This count is a reducible-chart filter, not an exclusion of every reducible distribution: two moderately-populated conic components, or several ruling populations, can pass it. It also must not count high labels with multiplicity at a colliding residue point as independent uses of the length-four quotient.
