# F252 — Real/binary rank separation approaching factor two on the same MM probe tensors

**Concrete result.** On a 3×m by m×3 product use the three fixed strict-ternary probe matrices
    (I_3,quad T=[[-1,-1,0],[-1,0,-1],[0,-1,0]],quad S=2I_3-T²=[[0,-1,-1],[-1,0,0],[-1,0,1]].)
For this very same integer tensor the exact rank over the reals (and C) is (3m), whereas over F2 it is (6m) for m=1,2,3,4, and at least (lceil 63m/11ceil+1_{mequiv4pmod{11}}) in general. It also has exact rank (6m) over Z, Z₂ and Z/2^j for m≤4. Here “strict ternary” describes the fixed probe tensor coefficients; the integer witness after the companion change need not itself have ternary factors (F251 has them for a different lift of the same residue tensor). This is a genuine comparison on the same ordinary-MM **probe** task, not a rank/exponent comparison of full multiplication.

**Uniform result.** For every d≥3, explicit integer d-probe families on d×m by m×d multiplication have rank exactly dm over R and C, but rank at least
    (dmleft(2-rac{1}{3·2^{d-1}-1}ight))
over F2, uniformly in m, with integer ceiling. The lower ratio tends to 2 with d. This does not claim that 2 is an upper ratio, nor asymptotic exactness in the binary field. No priority claim or publication.

## The strict-ternary d=3 example

A direct determinant gives (f_T(x)=x³+x²-2x-1). Modulo 2 this is (x³+x²+1), irreducible (no root at 0 or 1). The three matrices modulo 2 are (I,T,T²), a basis of the F8 field-action on F2³. Repeating over m inner lanes gives exactly F247/F248's three-output tensor after input and output basis changes, so their binary lower bounds and small exact ranks apply.

Over the reals T is symmetric, and its three roots are distinct: its characteristic polynomial is squarefree already modulo 2, hence in characteristic zero (or compute discriminant 49). It and S therefore have one common real eigenbasis; each of the (3m) coordinate products serves all three outputs by the same eigenvalue decoder. The identity slice gives the matching rank lower, over both R and C.

For the integral upper, e1 is a cyclic vector with a unimodular Krylov bank (its determinant is ±1, by the nonzero subdiagonal signs of T), so the probe span over Z is integrally equivalent to the companion action. The decoder passage from powers (I,T,T²) to (I,T,2I−T²) has determinant −1. In (A=\mathbb Z[z]/f_T) the coefficient functional (ell(z^{2})=1, ell(1)=ell(z)=0) gives a unimodular Frobenius pairing ((u,v)↦ell(uv)): its matrix in the power basis is anti-triangular with anti-diagonal 1 (all lower degree pairs zero). Thus the action pencil is integrally equivalent to the three coefficient outputs of the dot product over A without dividing by the field discriminant. The six integral products of a degree-two polynomial pair, with monic reduction, give upper 6m; mod 2 supplies matching lower when m≤4. No rank-n real basis is claimed integral.

## Uniform construction

Choose any monic irreducible degree-d polynomial (h_2(x)) over F2. Let H be its degree<d lower part with coefficients lifted to 0,1. Choose even (L>4^d d(d+1)^{d-1}) and put
    (f(x)=prod_{j=1}^d (x-Lj)+H(x)).
Then f mod 2 is h_2. At the two points (L(j±1/4)) the product term has magnitude ≥((L/4)^d), while (|H(x)|≤d((d+1)L)^{d-1}). The product changes sign across this interval, and the perturbation cannot change the endpoint signs. Thus f has d distinct real roots in disjoint intervals, while remaining irreducible modulo 2.

Take T the integral companion of f and use probe coefficient matrices (I,T,ldots,T^{d-1}). Over R (and C), all are simultaneously diagonalizable and the identity slice makes rank dm exact. Modulo 2 these probes span the field-action of F_(2^d); F250 gives (3(2^d-1)dm/(3·2^{d-1}-1)=dm(2-1/(3·2^{d-1}-1))), as claimed. The underlying integer probe definition depends on d but not m. No claim concerns the full output tensor or cryptographic use.

## Independent field-separation replay

`f252-replay/check_f252_field_separation.py` reproduces the strict-ternary S matrix, the characteristic polynomial, and both unimodularity checks (Krylov determinant −1 and coefficient Frobenius pairing determinant −1). It additionally checks irreducibility and **exact rational endpoint signs** for the uniform examples d=3,…,9 (42 disjoint real-root intervals). The universal ratio bound is the analytical consequence of F250, not inferred from the examples.
