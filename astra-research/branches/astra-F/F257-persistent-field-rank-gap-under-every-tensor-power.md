# F257 — Persistent field rank gaps under every tensor power of the same MM probe tensor

Let (T=T_{d,m}) be any one of the explicit probe tensors from F252/F254, with d output probes, m inner lanes, real rank dm and residue operator the repeated multiplication action of (E=F_{2^d}). Write (h) for tensor power. For d≥3, put (gamma_d=2-1/(3·2^{d-1}-1)). Then under **every** power,

    over R and C:  R(T^⊗h)=(dm)^h,
    over F2:       ceil(γ_d (dm)^h) ≤ R(T^⊗h) ≤ (μ_2(d)/d) (dm)^h,

where (mu_2(d)) is any witnessed exact cost for one E multiplication over F2. These tensors have the *same* asymptotic rank dm in both fields and geometric border rank ((dm)^h) after algebraic closure, but their ordinary finite-field rank-to-flattening ratios remain separated from 1 at **all** powers. For d=30 in F254 the coefficient tensor is 0/1 and the gap under every power is at least (2-6.21·10^{-10}). This is in contrast to a special family having a leading-one asymptotic expansion; equality of asymptotic rank alone does not force any vanishing relative excess.

**Exact quadratic seed.** Take (d=2), I and (T_2=[[0,1],[1,1]]) as binary probe matrices, repeated on m inner lanes. For the very same 0/1 probe tensor and every h,

    over R and C:  R(T^⊗h)=(2m)^h,
    over F2 and Z₂ and every Z/2^j:  R(T^⊗h)=(3/2)(2m)^h.

Thus this is an explicit strict-binary seed with exact two-field separation at every power and equal asymptotic rank. The local equality for the quadratic case is about Z₂ and its quotients, not an asserted integral CRT over Z. Neither result concerns the full MM rank nor exponent.

## Proof: scalar étale splitting followed by a single diagonal-output restriction

In the chosen trace-dual coordinates over F2, the seed is the map
    (E^m×E^m→E,quad (x,y)↦sum_i x_i y_i).
This is a linear equivalence of the **specified probe tensor** (the matrix entries of the multiplication action are another pairing convention), not just an abstract equality of dimensions. Tensoring h times gives the same kind of dot-product over the algebra (A_h=E^{⊗h}), with lane tuples of length h indexing (m^h) lanes. This follows by regrouping ordered basis factors and coefficient indices; each new lane is a separate input coordinate. Since E is finite separable and Galois, (A_h≅E^{d^{h-1}}): one step is (E⊗E≅\prod_{sigma∈\mathrm{Gal}}E), (x⊗y↦(xsigma(y))_sigma), by factorization of the primitive polynomial into distinct roots over E. So the tensor is the direct sum of (d^{h-1}) separate E-dot tasks of (m^h) lanes each. Computing independently gives the claimed upper; we do **not** assume direct-sum additivity.

For the lower, apply the base-linear output map (E^{d^{h-1}}→E) summing all component outputs. The result is literally one E-dot task of (m^h d^{h-1}) lanes, not a sum of hypothetical ranks. F250 yields the lower (gamma_d d m^h d^{h-1}). For d=2, the two-output pencil for the single E-dot has no base residue root and has exactly its number of lanes as cyclic-factor count, so F244 gives exact cost 3 per lane. The corresponding 3-product quadratic field multiplication upper (Karatsuba) gives equality. For the quadratic seed over Z₂ use the unramified algebra (O=\mathbb Z_2[z]/(z²-z-1)) since this is precisely the companion action of (T_2). The two roots over O differ by a unit (irreducible/separable residue), so the analogous factorizations split (O^{⊗h}) into (2^{h-1}) copies of O over Z₂. The pairing extracting the top coefficient of a quadratic product is unimodular, so the same action-to-dot identification works locally without dividing by the discriminant. Karatsuba and binary reduction prove all the stated exact local ranks. Reduction of a Z₂ coefficient identity gives the same upper modulo 2^j.

Over R, each original probe action is split diagonal and the identity slice is full, so every power reaches its flattening lower exactly; the same holds over C. Over an algebraic closure of F2 the action algebra splits into scalar summands, likewise giving the geometric border rank exactly equal to the full flattening. Taking h-th roots of the two F2 inequalities gives the stated asymptotic rank. Neither that limit nor the border statement implies a leading-one exact rank expansion. No publication.

## Independent quadratic local CRT replay

`f257-replay/check_f257_quadratic_power.py` matches the two literal binary seed probe forms to the quadratic coefficient outputs by unimodular left/output changes. It computes the actual CRT map on all tensor basis words by replacing each subsequent root with z or 1−z, checks invertibility modulo 2, and verifies all 1,020 basis products for powers h=1,…,4 and moduli 2,4,128. No high-degree multiplication rank has been assumed in this replay.
