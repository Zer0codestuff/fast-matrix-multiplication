# F248 — Integral decoder refinement: exact 24 products for four F8 lanes

**Result.** In F247's three binary probe family, write (R_m) for the exact rank. Then

    R_m ≥ ceil(63m/11) + 1_(m≡4 mod 11).

In particular (R_4=24), closing the first undecided size in F247 (which allowed 23). Hence (R_m=6m) for m=1,2,3,4. The refinement is an exact parity constraint on all decoder multiplicities, not a search, and applies for arbitrarily large m≡4 mod 11. It does not improve the asymptotic coefficient 63/11 by itself. No publication.

## Encoder geometry and the integer slack system

Use F247 notation. Let (r_a) be decoder counts indexed by a∈F8*, (s_u=|S(u)|−N) the slice defects, N=3m, and r=sum r_a. Let (t=1/a) reindex the decoder row and (J={3,5,7}) be the three inverse-related trace-one directions, in bit labels mod (z^3+z+1). The four active directions of decoder a are exactly ({t}cup tJ). Define the integer slack
    (w_t=sum_{v∈J} s_{t v}-r_{1/t}≥0).
The inequality is F247's compressed projector bound. Since every nonzero u occurs in exactly three of the (tJ), the slack sum is
    
    (sum_t w_t=3(4r−7N)-r=11r−21N.)

Two distinct decoder activity rows share exactly two active directions (independent binary linear forms on a 3-space), whereas a row shares four with itself. Double-counting (sum_{u∈{t}cup tJ} s_u) therefore gives
    (s_t+sum_{v∈J}s_{tv}=2r_{1/t}+2r−4N).
Eliminating (r_{1/t}) from these two equations, with C=2N−r, gives
    (sum_{v∈J}s_{tv}-s_t=2C+2w_t).

Label t by exponents i of z, so (z^i) runs through (1,2,4,3,6,7,5) and J has exponent set (3,5,6). With S denoting cyclic forward shift modulo 7, the last relation is
    (B s=2C\mathbf 1+2w), (B=-I+S³+S⁵+S⁶).
The explicit inverse is (4B^{-1}=-I+S+S²+S⁴), checked simply by multiplying the two polynomials and reducing (S^7=I). It follows that
    (s=C\mathbf 1+	frac12(-I+S+S²+S⁴)w).

In particular if (sum w=1), nonnegative integer w must be a single coordinate unit. The last numerator has four odd entries for such a w, so no integer s exists. The forbidden slack 1 is exactly (11r−63m=1) at (r=lceil63m/11ceil) when m≡4 mod 11. This excludes 23 at m=4, and the 24-product upper of F247 gives equality. Equivalently w mod 2 lies in the cyclic binary Hamming (7,4,3) kernel of ((I+S+S²+S⁴)) (can use the explicit inverse without naming the code).

**Evidence and limitations.** `f248-replay/check_f248.py` verifies the shift/inverse identity, enumerates every possible s composition for m=4,r=23, and checks the parity weight enumerator; all independently exclude the hypothetical 23. The constructive tapes for m≤4 are in F247. Nothing published.
