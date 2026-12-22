# F250 — Inverse triangles over every finite base field and every extension degree ≥3

**Theorem.** For (E=F_{q^d}) over (F_q), d≥3, let (R_{q,d,m}) be the bilinear rank of ((x,y)↦sum_{j=1}^m x_j y_j) on E^m with output in E (arithmetic charged in (F_q)). Put (N=dm, P=(q^d-1)/(q-1)), (L=q^{d-1}). Then

    R_(q,d,m) ≥ ceil(3 P N / (3 L − 1)).

The ordinary projective slice-weight count gives only ceil(PN/L). This is an analytical improvement in the linear-in-m coefficient, in every q and d≥3, and specializes to F247's ceil(63m/11) for q=2,d=3. It applies also to the d output probes of ordinary (d×m)-by-(m×d) multiplication obtained from the d-dimensional multiplication action of E. Any integral lifting of such probe matrices has the same lower by reduction (upper not generally supplied). No global MM rank or exponent implication.

## Triangle existence on the trace-one chart

Write Tr for the trace E→F_q. There are distinct x,y,z of trace 1 with
    
    x^(-1) + y^(-1) − z^(-1) = 0.

Constants of the relation sum to 1 in every characteristic. Construct with (t=x+y) and (z=xy/t=x-x^2/t). We need (\operatorname{Tr}(t)=2, \operatorname{Tr}(x)=1, \operatorname{Tr}(x^2/t)=0, t≠0).

* **Characteristic two:** choose trace-zero t outside the base field; the trace-zero kernel has dimension d−1≥2, so such t exists. Then (\operatorname{Tr}(x^2/t)=\operatorname{Tr}(x/\sqrt t)^2), and the linear forms Tr(x), Tr(x/√t) are independent since the two representing trace-dual coefficients are not proportional over F_q. Solve for values (1,0). Consequently y=t−x and z have trace 1; x≠y because t≠0. The reciprocal identity is direct.
* **Odd characteristic:** choose any t of trace 2; it is nonzero. Set (x=t/2+h) with (\operatorname{Tr}(h)=0). Then (\operatorname{Tr}(x^2/t)=1/2+\operatorname{Tr}(h^2/t)). The quadratic form (Q(h)=\operatorname{Tr}(h^2/t)) is nondegenerate on the trace-zero hyperplane: the ambient trace bilinear pairing ((u,v)↦\operatorname{Tr}(uv/t)) is nondegenerate, the hyperplane is perpendicular to t, and its orthogonal complement t is nonsingular because Tr(t)=2. Its dimension d−1≥2, so it represents −1/2. For completeness, diagonalize and restrict to two nonsingular coefficients a,b; the two sets ({a x^2}) and ({-1/2-b y^2}) in F_q each have (q+1)/2 elements, hence intersect. This gives h. If x=y then z=x/2 and cannot have trace 1 in odd characteristic, so they are distinct. In either characteristic no one of the trace-one points is zero, and z differs from x,y by the reciprocal identity.

Distinct points of this trace-one chart are nonproportional because any base scaling preserving trace 1 must be 1. Thus the triangle has three distinct projective directions. Multiplying by (a^{-1}) transports it to the chart (operatorname{Tr}(a u)=1) for any nonzero projective decoder [a].

## Defects and projective incidence

Choose trace dual input coordinates so the slice M_u is repeated multiplication by u; (M_u^{-1}=M_{1/u}). For a hypothetical r-term tape, group slots by projective decoder [a], rescaling one input factor of each slot so that every slot in that group uses the single chosen representative a. Its coefficient on a slice u is then (c_a(u)=\operatorname{Tr}(a u)).

For a fixed nonzero projective slice [u] retain the active terms (nonzero decoder evaluations). With (D_u) the invertible diagonal of their coefficients, (M_u=L_u D_u R_u). The active-slot matrix (D_u R_u M_u^{-1}L_u) is idempotent of rank N, and its difference (Delta_{[u]}) from the identity has rank (s_{[u]}=|S([u])|-N). This matrix is unchanged by replacing u with a base scalar multiple, because D and M scale together. On the block of [a], choose the representative u so (c_a(u)=1), and the projector compression is exactly (R_a M_u^{-1}L_a=I_{r_a}-(Delta_{[u]})_{aa}).

Use the three normalized representatives (a^{-1}x,a^{-1}y,a^{-1}z) just constructed. The signed reciprocal relation forces the signed sum of the three primitives (R_a M_u^{-1} L_a) to be zero. Their identity coefficients sum to 1. Thus (r_a≤sum_{[u]∈J_a}s_{[u]}) by rank subadditivity despite arbitrary cross-group dependencies. Multiplicative action of (E^*/F_q^*) on projective directions is regular; all decoder triangles are translates of one triangle, so each projective [u] is counted exactly three times when a ranges over all projective labels. Finally each decoder is active on L projective slices, so (sum s_{[u]}=Lr-PN), proving (r≤3(Lr-PN)) and the displayed lower.

No assumption about field multiplication algorithm upper bounds is used. This is a linear algebra rank statement for three-or-more matrix product probes; it is not an attack on a cryptographic scheme. Nothing published.

## Independent field replay

`f250-replay/check_f250_triangles.py` constructs and enumerates exact arithmetic in six small extensions (q,d)=(2,3),(2,4),(2,5),(3,3),(4,3),(5,3), including a base that is a proper subfield of the prime-coordinate implementation. All nonzero inverse checks, triangle relations, trace-one populations, projectivized translations and uniform incidence 3 pass. Generic proof does not depend on these fixtures.
