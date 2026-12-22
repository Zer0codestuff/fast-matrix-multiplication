# C1093. The common residue-cluster partition of a multiheaded characteristic-two quaternion arc

Let \(D/K\) be a characteristic-two quaternion division algebra. Suppose a residue-preserving seven-term formal approximation exists, and **each of the three roles has at least two distinct primitive reductions**. Then the partition of the seven term indices into equal heads is the same in all three roles; uniform scalar pole \(-2r\) is impossible if any heads collide. A role with just one reduction is not excluded by this theorem.

## 1. Uniform divided slopes including colliding heads

Take the common pure field from C1091, choose admissible low charts as in C1092, and write primitive columns \(a_i=x_i+y_i j\) with \(x_i=1+u t_i\), \(t_i\in O=K[[\varepsilon]]\), \(y_i\in F\otimes_K O\). The first coefficient in \(F\) is chart-normalized to 1. By C1091 all nonzero primitive pair differences lead in \(F\), i.e. every difference \(t_i-t_k\) is nonzero and \(\nu(y_i-y_k)>\nu(t_i-t_k)\). Apply the regular field-to-transverse shear killing any chosen two transverse columns: the divided difference of the removed transverse coordinates has positive valuation by this strict inequality, even if the chosen two residue levels coincide. The property is retained by the shear and its residue tensor is unchanged. Set
\[
   P_A(i,k)=\frac{x_i y_k+x_k y_i}{t_i+t_k}
             =x_i\frac{y_k+y_i}{t_i+t_k}+u y_i.
\]
After the shear \(P_A\) is zero on the two chosen pivots. All values have positive valuation. Define \(r\) as minimum valuation of a nonzero \(P\) over all unordered pairs in three roles. It is finite by conciseness. Equivalently it is the minimum over the differences \(P_A(i,k)+P_A(i,l)\), and cyclic analogues: each role's edge-value graph is connected by shared endpoints and has a value zero.

Each \(y_i=O(\varepsilon^r)\) follows from comparison with one pivot whose \(y\) vanishes. The ratio \((y_k-y_i)/(t_k-t_i)\) is also \(O(\varepsilon^r)\) by the displayed identity. No denominator estimate using the distinctness of residual levels is needed: exactly divide a pair difference by its scalar gap on the DVR,
\[
   (a_k-a_i)/(t_k-t_i)=u+j\text{-coefficient of order }\ge r.
\]
Modulo scalar components \(a_k a_i^{-1}\) equals \((a_k-a_i)a_i^{-1}\). Divide its covector chart by the scalar gap before primitive normalization. The \(u\)-coordinate of \(u x_i^{-1}\bmod K\) is \(1/x_i^2\), a unit, since \(x_i=1+u t_i\). Expanding the normalized transverse coordinates therefore gives precisely \(P_A(i,k)\bmod\varepsilon^{2r}\) by the same multiplication as C1092, now uniform even for close levels. For example the first-order transverse of \((u+Yj)(x_i^{-1}+x_i^{-2}y_i j+F\text{-correction})\) is \(u x_i^{-2}y_i+Y x_i^{-1}\); dividing by \(x_i^{-2}\) gives the formula. Its field-only correction changes normalization only at order \(\ge r\), hence produces transverse error \(\ge2r\). The left quotient gives the same formula.

The C1091 five-space tangent argument now repeats literally at order \(r\), so reduced \(P_A/\varepsilon^r\) equal \(z_i+z_k+c_A\), with the same \(z_i\) across all modes, and \(z\) is nonconstant by definition of \(r\). Let \(R_i=1/x_i\). The exact Laurent identity \(P_A(i,k)/u=((y_i/x_i)+(y_k/x_k))/(R_i+R_k)\) shows, on summing around any triangle and reducing after division by \(\varepsilon^r\),
\[
 (R_k^0+R_l^0)z_i+(R_l^0+R_i^0)z_k+(R_i^0+R_k^0)z_l=0.
\]
If a role has two different \(R_i^0\), this expresses every \(z_i\) as an affine function with nonzero slope of \(R_i^0\). So it has exactly the partition of \(z_i\) equality. This proves the common clustering assertion, even if some or all clusters have multiplicities. A monoheaded role has all \(R_i^0\) equal and its triangle identity imposes no such conclusion.

For any multiheaded role the same exact identity gives an expression \(Y_i=\alpha+\beta R_i^0+\gamma(R_i^0)^2\) for \(Y_i=(y_i/x_i)/\varepsilon^r\bmod\varepsilon\), with \(\gamma\ne0\): fix a pivot, expand \((R_i^0+R_k^0)(z_i+z_k+c)/u\), using \(z_i=\eta R_i^0+d\) with \(\eta\ne0\). Therefore the rescaled coefficient frames at order zero are the same cubic chart of C1092, now constant on each of the clusters in each role. Every four columns on four different clusters yield a unit minor of the rescaled matrices, and every triple on three different clusters has unscaled wedge valuation \(r\).

## 2. Which scalar-pole constraints actually follow from rainbow cuts?

If there are at least five clusters, any quadruple \(J\) meeting four different clusters has its primitive left contraction annihilating the **complement triple only if that complementary triple also has three different clusters**. For 7 terms and 5 or 6 clusters, the complement may repeat a cluster. Instead derive the needed determinant constraint using a different **pivot triple matching this same quadruple's complement** only when both sides meet distinct clusters; do not conclude uniformity for arbitrary \(J\) without checking that combinatorics. In the cases below all constraints used are rainbow on both sides.

- Seven clusters: every quadruple works; valuations are all \(-2r\), recovering C1092.
- Six clusters (one double, five singletons): every rainbow \(J\) containing one member of the double and three singletons has rainbow complement. So the five singletons have the same weight valuation \(v_s\) and the two double members have the same \(v_d=-8r-3v_s\). Quadruple of four singletons has complementary triple consisting of the double and one singleton, so it is not covered directly.
- Five clusters of sizes \((2,2,1,1,1)\): the rainbow \(J\) with one of each double and two singletons have rainbow complements. Hence singleton weights agree and each double's weights agree internally, with relation \(v_d+v_{d'}+2v_s=-8r\).
- Five clusters of sizes \((3,1,1,1,1)\): no partition into rainbow quadruple and rainbow triple is possible.

**The classification proved here is the common partition (and cubic rescaled frames), not a full four-cluster ceiling.** The above obstruction to naive weights uniformity is essential. As noted next, if uniform \(-2r\) can be shown by other means, then all collisions in the multiheaded regime are impossible. Until then five/six clusters remain open.

## 3. Uniform pole excludes any collisions, irrespective of all-high error

If the scalar weights all have valuation exactly \(-2r\), the rescaled seven-term tape is regular and its residue with repeated columns within each cluster has ordinary rank at most the cluster count. Its limiting tensor is the C1092 one-low/two-high field product \(\lambda(luv)\) in each of the three placements; it has zero terms with at least two low variables and arbitrary all-high block. Any such tensor has rank at least seven. Indeed first retain a graph over the two high input variables on the left, deleting two independent constituent slots using substitutions along the two free low variables. Such two independent restrictions exist because the left low variables are concise. In the resulting tensor the right low variables remain concise: on a left high graph, right low and third high the form is exactly \(\lambda(luv)\), since the extra multiple-low terms vanish. Delete two additional slots with independent right low restrictions, still keeping a high graph. Finally restrict the third variable to low. The result is exactly binary field multiplication in \(F\) paired via the nondegenerate \(\lambda\), since the two substitutions were high graphs and all multiple-low blocks vanished. This product requires three terms: a two-term formula kills one term on some nonzero left input and would have multiplication rank at most one, contrary to division. Thus the original tensor uses at least \(2+2+3=7\) terms, with no hypothesis on its all-high block.

Consequently any multiheaded colliding arc necessarily has a nonuniform pole profile, or all weights constant but not equal to \(-2r\) in the profile where there is no rainbow complementary split. The six-cluster and five-cluster partial determinant constraints are recorded above rather than assuming them away. Next target is recovering the missing determinant constraints via cuts with repeated-cluster slots.
