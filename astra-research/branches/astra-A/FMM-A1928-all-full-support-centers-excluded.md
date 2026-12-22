# A1928. Full-support projection centers cannot yield an A4/B5/C4 six-packet

For any full-core A4/B5/C4 graph as in A1925, a six-product formula is impossible if its bottom C-flattening has rank four and the two-dimensional projection center K⊂A₁*⊗B₁* has full three-dimensional B₁* support. No assumption on the four affine top-row offsets. In particular the entire generic interior **and the generic points on all five exceptional divisors** of A1925 are removed; the exceptional search now goes to C-flattening rank drop or a deficient-support center. No 152 witness or closure of A5 or the shortened cores.

## The exact gap-one mechanism with natives retained

If the rank-one matrices already in the B slice bank W span N, a hypothetical length-six formula (dim W=5) gives one reference dyad outside W. The projected six-space has one-dimensional quotient by W; after common normalization, W is spanned by its native dyads and differences from the reference. The rank-two differences have a shared row ray c and column ray a. Rank-one differences are safely allowed as natives, even if they do not have both shared rays. Thus we need to show that all eligible rank-two directions plus all natives together span at most four. Transformations in either projection space preserve these conditions.

If K contains no rank-one line, A1925 already shows this. If K, a two-dimensional space, has full three-dimensional right support, it cannot contain two independent rank-one lines (their own right support would have dimension≤2). So the new case is exactly one rank-one line, with canonical center
     
    K = span(e0⊗f0, e0⊗f1+e1⊗f2).

The normal form follows by including the one rank-one native, then using the two independent remaining right row vectors of a rank-two generator. Full right support is precisely what makes those right vectors independent modulo the selected native.

## Exact normal projection and the finite fibers

Use coordinates (p,q,r,s) on C, given by
     
    (z0 v2, z1 v0, z1 v1, z1 v2−z0 v1)
     
for projected rank-one pairs. Write M(u,v) for the full B slice, with bottom rows R(v), and write a=(a0,a1) in the two A blocks. If v≠0 and R(v) has rank two, a rank-two lift has rowspace exactly row R(v) and its column plane projects isomorphically to A₁. Two distinct lifts for the *same normalized v* sharing the same ray a with a1≠0 are impossible: their difference is a pure u slice of rank two and its linear map on the two-dimensional bottom plane is invertible, so cannot vanish on a1. If a1=0 there are no such rank-two-bottom lifts at all. The only bottom-rank-one v ray is v0=e0; the bottom nonzero row is ℓ0=e_q and its bottom coefficient direction is e1. Those are the only possible natives in W, with at most one for that v ray: the difference of two normalized native lifts would be a pure u slice with rank≤1, impossible.

For a fixed C ray c with a representative (p,q,r,s), solutions of the projection to c with z1≠0 normalize z1=1 and satisfy
     
    v=(q,r,s+t r),    r t²+s t−p=0,    t=z0.
     
With z1=0 only q=r=0 is possible. Outside that C line L, there are at most two noncenter v rays; at c=ℓ0 the exceptional identically-zero quadratic only gives v0. The v0 lifts, plus its possible native, have rowspace in span(c,ℓ0) if c≠ℓ0. Their u differences can use at most one primary ruling direction, and that direction must contain c (A1925's disjointness of primary ruling members). Any pure-u rank-two differences also use at most this same ruling direction. So their combined dimension is at most two (one v0 representative plus at most one pure u direction), and the other v rays contribute at most one eligible lift each, giving ≤4. At c=ℓ0 use the simpler bound v-span≤1 and u-span≤2.

## The entire exceptional C line, including shared A and natives

On L write c=(p,0,0,s). If s=0 then possible v support is only span(e0,e2); even allocating all u yields dimension≤4. If s≠0 there are three types:

1. the center v0=e0;
2. the rank-two stand-alone v*=e2 (among z1≠0 solutions);
3. the pencil v=(ω,−s,p) coming from z1=0.

For the pencil type, the two bottom rows are exactly c and d+ωℓ0 with d=(0,0,−s,p) in these coordinates. If a1=0, only center/pure-u directions are allowed and the dimension is ≤3. Otherwise no pure-u rank-two direction can contain a. Choose a basis (c,d,ℓ0,e) of C. On each pencil rank-two lift, its top two rows have zero e coefficient. If a1=(λ,μ), then λ times the c coefficient plus μ times the d coefficient of its two top rows equals the prescribed vector a0, after fixing a representative of a; the other rowspace equations are not needed. These are linear equations of the form
     
    E u + e(ω)=0,    H u + h(ω)=a0
     
with right-hand sides affine in ω and a common homogeneous kernel U. The first map E is nonzero: the primary C flattening is an isomorphism A₀*⊗B₀*→C, and contraction by the nonzero e-dual cannot vanish on all u. Therefore dim U≤1.

If there are at most one distinct eligible pencil parameter ω, it contributes at most one direction (uniqueness for fixed rank-two v), the stand-alone contributes at most one, and center rank-two lifts plus native at most two. Done. Otherwise interpolate a particular affine solution u(ω)=u_base+ω u_slope to the displayed linear equations. All pencil directions lie in the at-most-three-dimensional span H* of its affine base, its slope (whose v part is v0), and U in the pure u plane. We check that center directions do not enlarge H*:

* Any native at v0 has both top rows in span(ℓ0). Its e coefficient and its λ·c+μ·d coefficient vanish. It thus satisfies exactly the homogeneous slope equations at v=v0. Its difference with the slope lies in U.
* Any rank-two center direction sharing a must have a1 proportional to e1, since its bottom column image is that line. Hence λ=0, μ≠0. Its rowspace is span(c,ℓ0); its top rows' e and d coefficients both vanish. It again satisfies exactly those slope equations and belongs to H*.

The single stand-alone v* contributes at most one further direction, again by fixed-v uniqueness. This gives dimension ≤4 and contradicts the five independent B-slices. This proof includes choices of p,s where the ruling incidence degenerates. It does not use any generic transversality for the affine equations after putting the center in normal form.

## Exact replay and next direction

A1925 already supplies exact binary cubic minors with their five parameter factors. A1926/A1927 compute the optional native/ruling degeneracy coordinates on those hypersurfaces; their output is an independent sanity check on the canonical geometry, not an assumption of the universally quantified proof. Remaining K of B-support≤2 are 2×2 pencils (two rank-one points, one double point, or a wholly rank-one line). Next exact sieve: use the bottom-pencil common-root multiplicities, or study concurrent fibers on these pencils via explicit normal forms. A1928 handles exactly the A4/B5/C4 full-core family; does not yet rule out the possible A5 six-packets or establish any new global rank.
