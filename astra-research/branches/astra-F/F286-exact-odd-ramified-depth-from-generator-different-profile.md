# F286 — Exact optimum pole depth for the odd totally ramified abelian probes

**Local theorem.** Let p be an odd prime, E/Q_p a finite totally ramified **abelian Galois** extension of degree e≥2. Write e=cw, where w is the wild (p-power) order and c the tame order. Both input lattices project integrally onto O_E. For the output of one pure packet, fix cutoff A, so a supported value C lies in the ambient integer lattice iff v_p(C)≥A. Define m=2e−1, and for n≥1
```
H_p(n)=Σ_{l≥0}(ceil(n/p^l)−1).
```
For 1≤j<e put θ=j/e and
```
δ_j = [(j−1)(e−1) + w(gcd(j,c)−1) + (w−1)·1_{p|j}]/e .
```
For r between 0 and m put n=ceil((m−r)/p). For b∈{0,1,2} form
```
L(j,r,b) = 2δ_j + max{
    H_p(r) − θ(r−1−b) − 2j + 2 − b   [omit if r=0],
    H_p(n) − θ(r−b)                  [omit if n=0]
}.
```
Let Λ_p(e,c,w)=min_{j,r,b} L(j,r,b). The minimum worst intrinsic p-denominator depth over **all** exact m-term Q_p bilinear tapes equals
```
max(0, ceil(A+Λ_p(e,c,w))).
```
Thus the local coefficient-depth optimum depends only on p and the tame/wild orders, not the ramification break sequence of the abelian field. Do not extend this exact profile to p=2 or arbitrary nonabelian extensions. This is a fixed-rank rational coefficient result, not a rank/exponent theorem for ordinary matrix multiplication.

**Folded application.** For F270's odd p and p^k endpoint-loop probe, let e_i=(p−1)p^(i−1)/2, c=(p−1)/2 and w_i=p^(i−1). At every power h the exact optimum among rank-optimal **rational** tapes is
```
D_h = max(0, max_i ceil(A_i(h)+Λ_p(e_i,c,w_i))),
A_i(h)=hk−i+1/(p−1)−(h−1/2)/e_i.
```
At any degree-one level set Λ=0. In particular this closes the original F270 finite additive interval and recovers F284's uniform leading asymptotic. Both max and min have finite explicit ranges. Example p=3,k=3: e=9 and the top local Λ is 11/3; lower degrees have Λ=0, so exactly D_h=ceil((26h+11)/9) for every h≥1. For p=7,k=1 it recovers the earlier cubic D_h=ceil(2(h−1)/3).

## 1. Minimal possible different shift for a given normalized generator valuation

Normalize any Winograd interpolation generator t as in F284 §1 so that 0<v_p(t)=j/e<1. Set v_E=e·v_p. Let T and W be the tame subgroup of order c and wild subgroup of order w; abelianness gives a direct product. The action on the cotangent at any uniformizer defines a character into F_p*, since every automorphism fixes the residue field. It is trivial on W by group order and faithful on T: a nontrivial automorphism fixing the uniformizer modulo its square has a first nonzero change dπ₀^l mod π₀^(l+1), l≥2. Iterating multiplies this coefficient by the iteration count in F_p, so it cannot have prime-to-p order (the uniformizer generates E). Lift the restricted character on T to ω:T→μ_c⊂Q_p by Teichmüller units. Choose a tame eigenuniformizer π by averaging an arbitrary uniformizer π₀:
```
π=(1/c) Σ_{τ∈T} ω(τ)^−1 τ(π₀).
```
All summands reduce to π₀ mod π₀² before averaging, so it remains a uniformizer, and τπ=ω(τ)π. The powers 1,π,…,π^(e−1) are an integral basis: their valuations have distinct fractional parts, so a combination is integral iff every coefficient lies in Z_p. For σ∈W−{1} put λ_σ=v_E(σπ/π−1)≥1. The ratio is tame-invariant by commutativity, so c divides λ_σ. For σ=1 use λ=∞. For a nontrivial τ, ω(τ)≠1 has nontrivial residue, so ω(τ)−1 is a unit.

Let t have v_E(t)=j. The leading monomial in its integral π-basis expansion is a unit times π^j; every other monomial has valuation ≥j+1. Compare σ(t)−t, using that the automorphisms preserve valuations.

* For pure wild σ≠1: all monomial differences gain at least λ_σ; if p∤j, the j-th monomial gains exactly λ_σ by the binomial theorem and no higher-valuation basis monomial can cancel it. If p|j, the gain of that monomial is at least λ_σ+2: the terms with power 1≤l<p in (1+ε)^j have p-divisible binomial coefficients, and pλ_σ≥λ_σ+2 for p odd. Hence the lower bound is j+1+λ_σ in this case. It is attained by t=π^j+π^(j+1), whose second monomial gains exactly λ_σ because p∤j+1.
* For τσ with τ≠1: if ω(τ)^j≠1 then the leading monomial changes at exactly j. If ω(τ)^j=1, the leading monomial gains at least λ_σ≥2 (or is fixed for σ=1), because c≥2 and c|λ_σ for any nontrivial wild σ. The lower bound is then j+1, attained by the second monomial of t=π^j+π^(j+1), since ω(τ)^(j+1)≠1.

These comparisons show all lower bounds are attained simultaneously, and t=π^j+π^(j+1) is a generator since its difference from every nontrivial conjugate is nonzero. They also apply if j+1=e: the second monomial is still of strictly larger valuation, and the same binomial reasoning applies. The different exponent of E in v_E units is
```
v_E(f'_π(π)) = (e−1)+Σ_{σ∈W−{1}} λ_σ
```
by the integral power basis of π. For any primitive t, v_E(f'_t(t)) is the sum of its conjugate differences; the minimum is
```
j(e−1)+Σ_{σ∈W−{1}} λ_σ+w(gcd(j,c)−1)+(w−1)1_{p|j}.
```
Subtracting the field different and dividing by e yields exactly δ_j. There is no assumption that the normalized t of a given arbitrary tape is a uniformizer or has an integral power basis. In particular noncoprime j are not discarded.

## 2. Exact norm of an input eval form from trace duality

For one fixed generator t of valuation θ, let δ=v_p(f'_t(t))−v_p(Diff(E/Q_p)). By §1, δ≥δ_j. For a primitive projective node P_i=(A_i:B_i), write I_i=1 if it reduces to zero, else 0. Put ℓ=e−1. For an input x the homogeneous evaluation at that node of the polynomial in powers of t representing **a x** equals `Tr(a x R_i(t))` where
```
R_i(t) = ∏_{σ≠1}(A_i−B_i σ(t)) / f'_t(t).
```
In fact Lagrange interpolation of the degree≤e−1 polynomial at all conjugates of t evaluates the homogeneous polynomial at (A_i,B_i) by exactly this trace. The formula includes B_i=0. All the numerator factors have valuation θ for I_i=1 or zero otherwise, because each conjugate of t has valuation θ∈(0,1). With f=v_p(a), the minimum valuation of the input linear form on O_E is therefore
```
μ_i(a)= floor(f−δ+ℓθ I_i).
```
This uses the exact trace-dual lattice `Diff(E/Q_p)^−1`: scaling the form by p^−q is integral iff R_i(t)a p^−q lies therein. Equivalently derive the different inverse from the monic top coefficient pairing in the known integral basis of π (F270). The same formula holds for the second input isotope.

## 3. Exact minimization of the packet, with no approximated coefficient ranges

Write r for the size of the first-level zero-reduction node class, D_i for the projective collision count, and a,b' for the two isotopes in the field. The evaluated coefficient C_i(t) in projective interpolation degree 2e−2 has valuation θ(r−I_i)−D_i, as in F284. The actual output is multiplied by (a b')^−1. For primitive input lattices the minimum valuation of a rank-one tensor in a product basis is the sum of its minima in the three legs (evaluation on a basis pair with each minimizing coordinate suffices). For supported output c it contributes floor(v_p(c)−A) in our original lattice. Hence the intrinsic term depth is the nonnegative ceiling of
```
A+D_i−θ(r−I_i)+2δ−2ℓθ I_i
   + { v_p(a)−δ+ℓθ I_i } + { v_p(b')−δ+ℓθ I_i }.
```
Here braces are fractional part, always in (1/e)Z. Plain local multiplication corresponds to A=0. Full surjectivity of the ambient integral input lattices onto O makes their respective coefficients have the same minimum, not just upper or lower bounds.

Let u and v be the residues mod 1 of v_p(a)−δ and v_p(b')−δ, and b the number of these residues ≥θ. For I=0 the fractional sum equals u+v; for I=1 it equals u+v−2θ+2−b since ℓθ=j−θ. Within each prescribed b, both classes' costs increase with the same u+v, so choose the minimum u+v=bθ, by choosing residue 0 in a low class and θ in a high one. These choices are attained by scalar powers of π as isotopes. The coefficient depth raw costs become A+2δ+D_i−θ(r−b) at every ordinary node, and A+2δ+D_i−θ(r−1−b)−2j+2−b at every zero-reduction node.

For a first-level class of h0 nodes the smallest worst D_i is exactly H_p(h0): follow the densest path for the lower bound, then use a balanced p-ary subtree for attaining it, as in F282. Divide the m−r ordinary nodes among their p first-level classes as equally as possible; monotonicity of H_p means their worst class has optimal size n=ceil((m−r)/p). Class choices are independent for deeper digits; all resulting projective points can be represented exactly over Q_p (indeed use rational truncated digits). The minimum across all generators with that j is obtained at δ=δ_j, because δ enters as the common additive 2δ and does not change the feasible isotope residue set. Finally minimize over j,r,b. The ceiling and maximum with zero can be placed after the finite minimax because both are monotone. All choices for the upper are exact structural tapes, not polynomial approximations to T.

## 4. Rational attainability and folded powers

Each pure field packet of an optimal rational tape has the corresponding original cutoff a_γ of F270. It has a Q_p lower bound above. Conversely the local choices t and the isotopes may initially be only p-adic; the global rational field of that component is dense in its completion. Approximate them closely there in the original power coordinates, with the finitely many projective nodes chosen rational. Generator condition and nonzero isotopes are open; exact interpolation recovers the same multiplication tensor over Q at each such choice (not an approximate identity). The finite term coefficient minima in the original lattice are locally constant near these nonzero terms, so their p-depths can be kept **exactly** at the minimizing values. This is a one-prime assertion and does not promise simultaneous independent local minima at all primes. Apply this to each of the finite packets of a fixed h and reinsert rational CRT. The maximum a_γ at each level i is A_i(h) from F270, and additive local Λ at that level is independent of γ. Separation F269/F279 proves the matching global lower. In the e=1 component there is just the unique elementary term and Λ=0.

## Replay

`f286-replay/check_exact_ramified_depth.py` reproduces the index profiles by exact power-basis determinants for tame, pure wild and mixed folded cases; independently optimizes the finite formula, replays a set of exact algebra tensor terms, and compares with the F267/F269 cubic depth where applicable. This is not a classification of nonminimal tapes, and the finite enumeration is not a proof of the ramification comparison constants above. No publication.
