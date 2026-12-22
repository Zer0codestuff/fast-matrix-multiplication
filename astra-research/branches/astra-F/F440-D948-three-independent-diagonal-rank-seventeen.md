# Exact 2-local rank seventeen for all three independently moving diagonal vertices

Use the D948 exterior incidence model in the regular D956 gauge, with three **independent** parameters
[
                 x_a=y_a=1+2u_a,qquad a=0,1,2.
]
Let (T(u_0,u_1,u_2)) be the native 4×4 cyclic matrix multiplication tensor minus the 32 resulting exterior atoms. There is a symbolic 17-product rational chart for the entire three-variable family. All its coefficient denominators are odd on **every one of the eight** parity triples, so its values are 2-integral for every (u_ainmathbb Z_2). The binary reduction is the literal D961 residual, so the core has **exact rank 17** over Z₂ and every Z/2^k. This includes the regular u_a=0 edges and the genuinely nondegenerate open where all three differences (x_a-1) are nonzero. The parameters are not required to coincide (unlike F436). This is the three-diagonal slice (r_a=1), not the full six-parameter torus with all slopes free.

Equivalently the formula is exact over the polynomial ring in the three parameters localized by the native exterior denominators and the displayed odd factor denominators. That ring also has exact core rank17 because it maps to the same F₂ tensor at the binary specialization. The native dense formula remains 49 with its marked exteriors where factored; this is not a full M4 exact-rank improvement.

## Exact factor proof, not sample extrapolation

The certificate stores 17 triples of length-16 rational coefficient arrays. Reconstruction used 455 rational calibrations on a degree-12 simplex, first recovering common per-factor denominators by modular finite differences and exact Newton differences. For a single slot's remaining last-mode factor, instead of overfitting its high degree, solve its scalar rational coordinates from the literal native (2,0) first/second slice after subtracting the other 16 terms, divided by that slot's known first/second coordinate product. This only constructs a candidate factor. FLINT then clears the global total-degree-20 denominator and verifies **every one of the 4,096 full native polynomial identities** against the three actual D948 projector families in D956 gauge. No assumption of degree-from-sampling enters the proof. The checker separately reduces every numerator/denominator to an integer primitive pair and checks all exact denominator parity evaluations. There were zero even exceptions across the whole tape.

There are only eleven distinct irreducible denominator factors (up to constants), all visibly odd on binary parameter triples:
[
egin{gathered}
 2u_apm1quad(a=0,1,2),\
 4u_1u_2+1,quad
 4u_1u_2-2u_1+4u_2^2+2u_2-1,quad
 4u_1u_2+2u_1+1,quad
 2u_1+2u_2+1,quad
 4u_0u_1+4u_0+1.
end{gathered}
]
This denominator structure is a 2-adic integrality certificate, not a claim of separate native noncentral locality (some factors genuinely depend on remote vertices in this chart).

## Boundary scout and replay

As a falsification check on one obvious route to 16, factor each whole product into the three primitive polynomial vectors and a common rational scalar. All seventeen scalar numerators are constant. On the finite open where the native target exterior denominators and that slot's scalar denominator are units, a coordinate ideal check certified that none of its primitive vectors vanishes (40 nontrivial ideals). Thus no finite slot-zero specialization of this *particular chart* is obtained by this regularity test. It does not exclude other arcs, alternative decompositions, more singular pole/zero limits, or global ranks over Q.

The exact payload is `f440-replay/verify_F440_independent_diagonal_symbolic.json` (SHA 05f449e62f25fa28ab37c560adb1cb0b58051be9d748b03a58f986e45c9eb89c). The native source verifier `verify_F440_independent_diagonal_symbolic.py` reads pinned D948/D956 projector data, recovers the single remaining factor, and performs the complete symbolic identity and parity check. An independent verifier may read the final integer rational coefficient payload as data and omit all reconstruction. No external publication, rank record, or claim for all six D948 parameters is implied.
