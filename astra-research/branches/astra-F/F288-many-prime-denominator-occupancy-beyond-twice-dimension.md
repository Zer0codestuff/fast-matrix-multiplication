# F288 — Many-prime coefficient obstruction strictly beyond twice dimension

**Main theorem.** Fix 0<ε<1. For large Y let P be the set of primes 5≤p≤Y. Form the literal 0/1 probe tensor \(T=\bigotimes_{p\in P}T_p\), where (T_p) is the e=(p−1)/2 folded path probe from F270 at k=1. Put \(d=\prod_{p\in P}(p-1)/2\) and (N=d^h). Fix (h≥72log(6/ε)), rounding up. The power \(T^{\otimes h}\) is still a literal 0/1 tensor of matrix-product probes. Its real rank is N and rational rank is (2−1/d)N. For **every** exact rational tape of length (r≤(3−ε)N), including lengths strictly greater than 2N:

1. At each p in P, at least εN/4 **individual displayed rank-one tensors** have a nontrivial p-denominator.
2. Some single slot has denominator radical at least
   ```
   exp([ε/(4(3−ε))] Σ_{p∈P} log p).
   ```
   The same slot has at least that logarithm divided by log Y distinct denominator primes. In particular with h fixed it has radical \(N^{\Omega_\epsilon(1)}\) and \(\Omega_\epsilon(\log N/\log\log N)\) distinct primes.
3. At the cost of a factor 1/8 in the displayed logarithm, some **scalar contribution of one slot** on two literal 0/1 inputs and one 0/1 output functional has that same polynomial-radical and many-prime behavior. This is not just the lcm of arbitrary output tensor entries.

A tensor term denominator is the lcm of its rational coefficient denominators in the original bases; its conditions are invariant under rescaling its three factors with total scalar one. “Radical” means the product of distinct prime divisors. Statement 1 also excludes tapes below (3−ε)N over any localization omitting even one prime in P. This residue theorem by itself does not show depth Ω(h) at a single fixed prime (addressed separately by F290), nor concern full square matrix multiplication.

## 1. Robust Bläser bound after a tensor perturbation

Let A be a finite-dimensional unital algebra over any field, J its radical, and \(N=\dim A\). Let (S) be an arbitrary perturbing tensor whose three individual flattening ranks are (b_A,b_B,b_C). For any integers a,b≥1,
```
R(T_A−S) ≥ N+dim J^a+dim J^b−dim J^(a+b−1)−b_A−b_B−b_C.       (R)
```
The three subtractions are charged on their own legs; no rank bound for S as a tensor follows from these three numbers alone.

First recall the mechanism of [Bläser's radical bound](https://doi.org/10.1016/j.tcs.2004.09.029), including the triangular product lemma reproduced in [Landsberg, §5.6.3](https://people.tamu.edu/~jml/simonsclass.pdf). If (U+J^a=V+J^b=A), then \(\langle UV\rangle+J^{a+b-1}=A\). For (0≤i≤a+b−2) split i=i₁+i₂ with i₁<a and i₂<b. Products of (J^{i_1}) and (J^{i_2}) span (J^i), with (J^0=A). Lifting each input into U,V modulo the respective radical powers changes its product only in (J^{i+1}) by the strict inequalities. Thus each (J^i) is contained in \(\langle UV\rangle+J^{i+1}\), proving the claim by iteration. Also U contains (1+z) for z∈J^a and hence contains a unit. These observations are valid over finite fields as stated.

Start with a decomposition of (T_A−S). Its first flattening restricted to (J^a) has rank ≥dim J^a−b_A: multiplication there is injective as a first-input tensor map, witnessed by its second input 1. Pick that many surviving first forms whose restrictions to (J^a) are independent (if the bound is negative, pick zero). Their common annihilator U obeys (U+J^a=A), and kills those actual slots. On U the second flattening of the true multiplication restricted to (J^b) still has rank dim J^b, by evaluating at a unit in U. Thus we can next eliminate at least dim J^b−b_B **other** surviving second forms, with resulting (V+J^b=A). The image of (T_A−S) on U×V has rank at least \(N-\dim J^{a+b-1}-b_C\) by the triangular product lemma and the output flattening of S. This many slots remain. Adding these three disjoint charges gives (R).

## 2. Mixed-characteristic use: do not reduce any bad slot by itself

Let an integral target T have residue multiplication (T_A) over F_p. In a Q_p tape with r terms call bₚ of them bad, meaning nonintegral as rank-one tensors. Their **sum** is integral (target minus all good terms). It has each flattening rank at most bₚ over Q_p and still at most bₚ after reduction, by vanishing integral minors. Reduce the good terms only. They give a tape of length at most r−bₚ for (T_A-S), where S is the reduction of that integral bad sum. Formula (R) implies
```
r+2bₚ ≥ N+dim J^a+dim J^b−dim J^(a+b−1).                       (P)
```
The proof allows arbitrarily deep poles and arbitrary cancellation among the bad terms. It has not expanded their digits, or assumed they reduce to rank ≤bₚ as three-tensors. It generalizes the ordinary mod-p Bläser barrier from “there exists a pole” to a linear **occupancy** estimate throughout the range r≤(3−ε)N in the examples below.

## 3. Product of folded separable orders with a different radical at each prime

Identify each side with its path algebra order using the integral bases from F270, and tensor those unimodular identifications. Over Q the real cyclotomic factors (E_p) are linearly disjoint: the full cyclotomic field on the square-free conductor product has Galois group the product of the single-prime groups by the integer CRT, and the same independence holds in the individual real subfields. Thus the rational base algebra is their compositum of degree d, and its h-th power is a product of d^(h−1) copies of that field. The exact rational rank follows by F279/standard separable multiplication rank; the real algebra splits entirely into N scalars. Each actual integer probe matrix remains 0/1 under the tensoring.

At a chosen p in P, the p-factor has residue ring F_p[u]/u^{d_p}, where d_p=(p−1)/2, after the generator shift from F270. All other factors are finite étale at p: their root-of-unity inverse pairs have distinct residues at p≠p' (argument of F280). Their tensor product and powers are still finite étale. Hence the h-fold residue algebra at p is a product of copies of the truncated h-variable algebra over finite field extensions of F_p. The radical and its powers have normalized dimensions exactly
```
dim J^s / N = Pr[S_h≥s],
S_h = sum of h independent variables uniform on {0,…,d_p−1}.
```
Indeed the positive total monomial degrees form the nilpotent ideal, its quotient is the étale part, and its powers are the spans of degrees at least s. This reasoning is unaffected by field-splitting degrees in the other factors.

Take a=b=s=ceil(h(d_p−1)/3). Relative to mean h(d_p−1)/2, each threshold s and 2s−1 is on its appropriate side at normalized distance at least h(d_p−1)/12 when h≥12; bounded independent-variable Hoeffding yields a tail ≤e^(−h/72) on each side. Thus the RHS of (P) is ≥(3−3e^(−h/72))N uniformly in p and d_p≥2. For the chosen h, 3e^(−h/72)≤ε/2; all p individually have bₚ≥εN/4.

## 4. Single-slot incidence and bounded entry tests

Sum the per-prime occupancies weighted by log p. This gives
```
Σ_i log rad den(t_i) ≥ (εN/4) Σ_{p∈P}log p,
```
and dividing by r bounds one actual term as asserted. Because every weight is ≤log Y, the chosen slot also carries at least its guaranteed weight divided by log Y many distinct primes **within P**. Classical PNT gives both \(\sum_{p\in P}\log p\sim Y\) and \(\log d=\sum_{p\in P}\log((p-1)/2)\sim Y\); the latter follows since \(\pi(Y)=o(Y)\). Hence (log N∼hY) for fixed h. In particular the entire palette can be necessary even for tapes that use substantially more slots than the exact rank.

For one fixed high-weight slot, at each p locally absorb scalar valuations into a scalar and take its three coefficient vectors primitive over Z_p. A primitive nonzero linear form on a uniformly random vector in {0,1}^N is nonzero modulo p with probability ≥1/2: condition on all but one coordinate of nonzero coefficient, and at most one of the two remaining choices zeros it. Take the two input vectors and the evaluating output covector independently. A slot carrying any given palette p retains its full p-pole upon this contraction with probability ≥1/8. The expected retained weighted palette is at least one eighth of the original weight, so one choice of literal 0/1 inputs and test covector gives the scalar version. The choice need not maximize every prime simultaneously, and the sum of all tape slots still gives an integer on those inputs.

## 5. Separate extension at unramified primes for a single growing folded seed

A useful second robustness statement applies when the residue algebra is
\(\prod_i\mathbb F_{q^{e_i}}\). Designate a subset of its fields of degree ≥D≥2, of total dimension N_H and count s_H. For a tape of integral target of r terms, let b_q again count the individual q-nonintegral terms. Then
```
r + (1+1/q)·D/(D−1)·b_q ≥ N+(1+1/q)N_H−2s_H.                 (E)
```
To see this use the same integral bad residual; its first-input kernel V on reduction has dimension a≥N−b_q, so on V×A only the good reduced tape remains. Any designated field on which the coordinate projection of V has rank ≤1 imposes at least e_i−1 independent annihilators supported on that very component. These supports are disjoint, so the sum of all such deficient degrees is ≤D/(D−1)b_q. Choose a basis of V* from first factors of the retained tape (they span V*, since true multiplication with second input 1 is injective). In its dual basis in V choose two vectors with independent projections for each nondeficient designated field. Their combined span W has dimension ≤2s_H and is obtained by killing the other basis forms, so at least a−2s_H good slots vanish. A uniform x∈W is nonzero in each of the selected component fields with probability ≥1−1/q², so its expected multiplication slice rank is ≥(1−1/q²)(N_H−D/(D−1)b_q), regardless of dependence between components. Each remaining term is active on at most a fraction 1−1/q of W. Charge the expected rank and the eliminated slots to r−b_q to obtain (E).

For the *single* growing folded p=3 seed of F280, e=3^(k−1), take h≥k−1 and let r≤(2+η)N with η≥0. At an inert q≡2,4,5,7 mod9 the top fields are of degree e, with (N−N_H≤N/3^h≤N/e) and (s_H≤N/e). Formula (E) yields, uniformly over q≠3,
```
b_q ≥ N/(q+1)−O(N/e+ηN)        (at the indicated inert primes).
```
Let \(Z=\min(e,\lfloor\eta^{-1}\rfloor)\), taking Z=e if η=0. As Z→∞, sum up to Z over the palette of inert prime q, weighting by log q. The PNT in the four fixed classes mod9 and partial summation give \((2/3+o(1))N\log Z\) total weight on the right, with the cumulative error O(N) because ((e^{-1}+η)Z≤2). Thus a single term has log radical of denominator outside 3 at least \((1/3-o(1))\log Z\), even from **above** twice dimension when η>0 tends to zero (e.g. r≤2N+N/e, Z=e). Unweighted counting gives \((2/3+o(1))N\log\log Z\) total prime incidences and an actual term with \((1/3-o(1))\log\log Z\) distinct such primes; this may be a different term. The main primorial theorem requires a different family but allows fixed positive slack over 2N.

## Replay and scope

`f288-replay/check_robust_residue.py` tests the triangular lemma under lifted affine complements and an arbitrary perturbation, and checks the first-kernel/code-step of (E) in finite fixtures. Citation to Bläser is for the original radical method, not for the mixed-characteristic residue perturbation or its multi-prime incidence application. The original matrix-product probes are exactly the integral folded tensors; computing the entire square product is outside this claim. No publication.
