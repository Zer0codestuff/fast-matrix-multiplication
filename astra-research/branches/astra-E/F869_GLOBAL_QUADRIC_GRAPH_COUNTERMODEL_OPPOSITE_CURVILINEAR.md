# F869. Global on the quadric: opposite curvilinear graph countermodel with degree-bounded numerator at every order

Private exact NEGATIVE control, deeper than F867/F868. It rules out a proposed shortcut based solely on a globally (4,4)-degree-bound graph and its projected center scheme on the quadric D=P¹×P¹. It does NOT give simultaneous total projected-Koszul term-image sheaves on P³, or an approximation tape. In particular it need not satisfy the extra short-center/ambient tensor equations F847/F849/C1072.

Work in char0 (construction of the graph itself works whenever the chosen smooth data exist). Choose a smooth (4,4) polynomial F and generic (3,3) polynomial S, both with nonzero top affine coefficients x⁴y⁴, x³y³, with 24 distinct affine common points (x_i,y_i), all y_i distinct. Require F(x,0) and F(0,y) to have their degree-four leading coefficients nonzero (an open choice); normalizing top constants is harmless. Choose positive integers L>23M. Over R=k[[ε]], set

    fε(x,y) = ε^(4L+4M) F(x/ε^L,y/ε^M),
    sε(x,y) = ε^(3L+3M) S(x/ε^L,y/ε^M).

Homogenize of degrees (4,4) and (3,3) respectively. The special f is a nonzero constant times g=x⁴y⁴; the special s is a nonzero constant times x³y³. The generic f-curve is smooth and s meets it transversely at exactly 24 affine points. Over the generic field these are exactly (ε^L x_i, ε^M y_i), so no points escape to infinity in the special fiber.

## 1. Actual globally defined determinant and numerator of degree (4,4)

On D_R take the meromorphic graph matrix from two trivial width-coordinate bundles to the dual pair

    C = ε^k · D_num / fε,
    D_num = sε · r_R^T r_L,

with k≥1, and row-valued sections r_L=(Y_1,ε^{N_L}Y_0) of O(0,1) and r_R=(X_1,ε^{N_R}X_0) of O(1,0). Here X_1/X_0=x,Y_1/Y_0=y, choose N_L>4M,N_R>4L. Thus EVERY coefficient of D_num and f is of global bidegree (4,4). The rank-one numerator has no factor fε. The two mutually orthogonal saturated graphs on D_R have projections precisely

    K_L = {u in O_D_R² : r_L u ∈ (fε) locally},
    K_R = {v in O_D_R² : r_R v ∈ (fε) locally},

where the divisibility is interpreted as restriction zero in O_{Fε}(0,1) or O_{Fε}(1,0), respectively. Indeed at each height-one point of f on the regular total base, sε and the appropriate rows are generically nonzero with the full graph pole f, so graph integrality imposes just those conditions, and away from f there is no restriction. Equivalently compare by factorial local intersection at height one. No pole along ε arises, so in the actual graph M the opposite coordinates vanish mod ε, and similarly for N. This is not a statement about global algebraization of the monic spectral equations on P³.

## 2. Special high ideals are pure, separated, and opposite

Near p₀ write r_L=(y,ε^{N_L}) and f=fε. Put F_L=f(x,0)/ε^{4M}; this is regular with F_L,0 a nonzero multiple of x⁴. For u=(u₁,u₂) satisfying

    y u₁ + ε^{N_L} u₂ = f w,

reduce mod y. Since F_L not divisible by ε and N_L>4M, the general solution mod y is

    u₂ = F_L v (mod y),     w=ε^(N_L−4M) v (mod y).

Thus after writing u₂=F_L v+y q,w=ε^(N_L−4M)v+y r, the first coordinate equals

    u₁=f r − ε^{N_L} q + ε^(N_L−4M) (f−ε^{4M}F_L)v/y.

Its reduction is precisely g times the free r and has no term coupled to u₂. The reduced image is exactly (g)⊕(x⁴,y). The projection is injective on reduction because the integrality lattice is ε-saturated (if εu is in it, ε is regular on the flat curve f=0, so u is in it); equivalently the displayed reductions have the exact three generator relation. Similarly r_R with x and N_R>4L yields (g)⊕(x,y⁴). Away from p₀ the residual high point defect is absent. This calculation explains why N STRICTLY greater than the axis restriction exponent is useful: equality can instead produce the mixed reduction in F846.

## 3. Centers with correct global degree and projected monomial closure

At ε≠0 the rows never vanish and hence locally on f the rank-one graph matrix has scalar factor exactly sε in unit frames. Thus the same local graph exact sequence gives the horizontal length-24 defect, at the actual 24 transverse intersections. At each the local term-singularity type is the C1020/F867 rank-two codimension-three Koszul type upon adjoining a local monic z-action. Its horizontal count does not arise by assuming that a finite projection of the special fiber preserves length.

For the projected Hilbert scheme, let P(y) be the unique interpolation polynomial of degree ≤23 with P(y_i)=x_i. The separately compactified projected scheme is explicitly

    product_i (y−ε^M y_i) =0,
    x−ε^L P(y/ε^M)=0.

This is finite free of rank 24 over R by the monic first polynomial. Since L>23M the second line has leading x (all other coefficients have positive order), and the special ideal is (x,y²⁴), monomial and Borel-stable along the y-ruling. Its horizontal fiber is exactly the original intersections, hence it is the genuine flat projected closure. The initial local graph polar numerator can share a ruler after removing its regular part, so the uniform F845/F866 contradictions correctly do not apply.

One may put z=0 for these points to get a full Borel-fixed limiting center scheme on P³, or prescribe higher-order distinct normal center positions in the local chart; this does not assert such choices satisfy the shared tensor's globally linked short equations. In summary even a graph that genuinely glues on D with the expected divisor degree, the two complete ruling pencils as quotient maps, opposite pure special ideals, and generic projected centers is not a contradiction. Any proof must use additional native spectral/projected-Koszul data in the normal neighborhood or the secant parameterization, not just this determinant line, pole graph, and center Hilbert budget.
