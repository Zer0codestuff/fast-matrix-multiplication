# A logarithmic-scale finite lower bound at the thin matrix multiplication threshold

Let `T(N,K,N)` be ordinary multiplication of an `N × K` matrix by a
`K × N` matrix. Write BR for **geometric border rank** over the
algebraic closure of the base field. Uniformly in every characteristic,
for integer `K→∞` with `K≤sqrt(N)`,

    BR(T(N,K,N)) ≥ N² + (1/(4e²) + o(1)) K⁴ / ln K.

In particular, at `K=floor(sqrt(N))`,

    BR(T(N,K,N)) ≥ N² + (1/(2e²) + o(1)) N² / ln N.

This also lower-bounds exact split bilinear rank over every field and
over the integers. It improves the known additive `N K` scale when
`K³/(N ln K)→∞`; at the square-root endpoint the ratio of the additive
terms tends to infinity as `sqrt(N)/ln N`. It is **not** a new ordinary
matrix multiplication exponent, an algorithm, or a lower bound with a
leading constant strictly greater than one. The known leading upper
constant at the endpoint is two.

The proof combines classical border substitution, the returned-label
mask completion of the Ultra5 branch, and the December exact rectangular
exponent theorem. The new step is to charge substitution on the large
leg and evaluate the full curved exponent at the surviving log shape,
rather than bound the survivors only by their flattening or one Koszul
map. A constant fraction of the largest leg suffices. Section 4 shows
that this first-leg substitution proof with an asymptotic-rank terminal
oracle has the sharp leading additive term at the endpoint.

## 1. Residual lower bound without a finite-size density loss

Work over the algebraic closure F. Recall `AR(S)=lim_j R(S^j)^(1/j)`
for tensor powers (the limit follows by submultiplicativity). Bini's
coefficient-extraction argument gives `AR(S)≤BR(S)`. This holds for
geometric border rank: take a degeneration over F after curve selection
and completing the parameter; a finite truncation of its Laurent maps
gives a polynomial presentation. In the jth power one coefficient is
extracted with polynomial overhead because the original presentation
is fixed. Monotonicity of BR under degeneration and AR under exact
restriction will also be used.

Use the orientation in which the retained leg is a matrix of size
M-by-N and the opposite physical index has size K. An m-dimensional
linear space H on that leg degenerates to a physical mask P of m cells.
Indeed choose echelon pivots in the entry order with distinct weights
`iN+j`. These weights are a sum of a row and a column weight.
Rescale each basis vector by its pivot weight after applying the row
and column torus. The torus scalings are balanced on the other two
physical factors by the ordinary multiplication symmetry, giving a
Laurent degeneration of the residual tensor. Thus
`BR(T|H)≥BR(T_P)≥AR(T_P)`. Echelon coordinates and dimension are over
F; subspaces need not have a physical rectangle over the original field.

For completeness, here is the mask step (the returned-label
construction from Ultra5's `sharp-residual-catalytic-review`). Use
cyclic tensor orientation so the mask is on the right factor of
`T(K,M,N)`. Bucket its nonempty rows dyadically by degree.
One bucket with s rows and t nonempty columns has at least
`m/(1+floor(log₂ N))` edges and minimum degree δ at least half its
mean degree. By choosing uniform column permutations and a union bound,
`q=O((t/δ)(1+ln(st)))` copies of the bucket cover the whole s-by-t
rectangle; we may take q≤t by using all cyclic shifts if cheaper.
Assign each dense right entry to its first covering permutation, with
zeros in redundant positions. The left matrix stays identical, and
the output bank for each permutation is inverted and summed. This
is an exact restriction from `T_P⊗D(q)` to `T(K,s,t)`, where D(q)
is an index shared on the right and output legs only, not a full direct
sum. Crop to `q floor(t/q)` columns and rewrite the column as a pair;
this **returns D(q)** alongside the smaller `T(K,s,floor(t/q))`.
Apply the same wrapper successively to each copy of the masked product.
After j copies there is still just one rank-q label, so taking jth
roots shows that the smaller dense rectangle's AR is at most AR(T_P).

Now apply this entire argument to each **fixed** power `P^u`. Its
m^u entries give a recovered rectangle with area in
`[m^u/poly(u+1), m^u]`, because degree bucketing and the union bound
lose only factors logarithmic in the powered dimensions. Each side
is bounded above by the respective original side to the power u.
Take a subsequence of the recovered log sides divided by u. Their
limits sum to h=ln m and lie in the prescribed `ln M, ln N` box.
The ordinary exact rectangle exponent Ω is continuous, convex and
symmetric (padding, tiling and tensoring); it gives exactly the
logarithm of AR for fixed ordinary integer rectangles. Hence the
least possible limit value is attained at the most balanced pair
permitted by the box. Write it as (x,h−x), where

    x = clip(h/2, [max(0,h−ln N), min(ln M,h)]).

We conclude for **every** retained subspace H that

    BR(T|H) ≥ exp(Ω(ln K,x,h−x)).                         (1)

No logarithmic cover loss remains in (1). Here the tensor-power
argument for returning the wire is used for each fixed mask (and
each fixed mask power) before taking the outside limit; neither q nor
a cover family needs to be uniform across powers.

## 2. Pay for removed coordinates, then use the curved shape

Border substitution on a concise leg of dimension MN gives, for each
`1≤m≤MN`, a subspace H of dimension m on that leg such that

    BR(T) ≥ MN−m + BR(T|H).

This is Landsberg–Michałek, Proposition 1.1 of the journal version.
It holds over all algebraically closed fields: for each rank-R
source approximation choose an m-plane annihilating MN−m selected
first factors, and use the proper Grassmannian to take a limit of
the planes. The rank limit of the restrictions is at most
R−(MN−m). Equivalently, lift the limiting plane by the tautological
free family along the degenerating curve and take coefficient limits.
The possible choice of H is why (1) must hold for all subspaces.

Combining gives the general finite formula

    BR(T(M,K,N)) ≥ MN + max_m [ exp(Ω(ln K,x,h−x)) − m ].      (2)

Take M=N. Then x=h/2, and for `K²≤m≤K⁴`, put a=ln K.
The exact rectangular theorem (side logs sorted) is

    Ω(u,v,w) = u+v + max(0,(u+v)w−uv)²/(4uvw),   u≥v≥w>0.

Here u=v=h/2 and w=a; substituting gives simply

    Ω(h/2,h/2,a) = h + (4a−h)²/(16a).                      (3)

Choose m=floor(K⁴/e²), which lies in the allowed interval for K≥3 and
m≤N² when K≤sqrt(N). Then 4a−h=2+o(1), m=(e^−2+o(1))K⁴, and
`exp((4a−h)²/(16a))−1=(1+o(1))/(4a)`. This proves the advertised
constants, including for floor(sqrt(N)).

An entirely rational finite corollary for integer `K≥3` with
`K≤sqrt(N)` is

    BR(T(N,K,N)) ≥ N² + ceil(K⁴ / (36 ceil(log₂ K))).

Use m=floor(K⁴/8), so K²≤m≤K⁴ and m≥K⁴/9 for K≥3.
Then 4a−h≥3 ln(2)>2 (use the leading term of the atanh series),
and `exp(z)−1≥z` and `ln K≤ceil(log₂ K)` give the bound.
The finite formula (2) is stronger than this convenient corollary.

## 3. Unequal sides exactly on the critical curve

Let A=ln M≤B=ln N, with A/B bounded below by a positive constant.
Take the critical integer width `K=floor(exp(AB/(A+B)))`. Then
the same argument gives

    BR(T(M,K,N)) ≥ MN +
        (1+o(1)) MN (A/B)² / (e² (A+B)).

Indeed choose m=floor(MN/e²). If B−A≥2+o(1), clipping gives
log sides A and B−2+o(1). The numerator before squaring in the
curved formula is `2 A²/(A+B)+o(1)`, up to the vanishing
log rounding of K. The denominator is
`4 A² B(B−2)/(A+B) · (1+o(1))`. If B−A is bounded by 2+o(1),
use the balanced clipped sides when permitted; both sides equal
`(A+B)/2+O(1)), their product differs from AB by
`A+B+O(1)), and the numerator is `(A+B)/2+O(1)`.
The excess log rank is then `(1+o(1))/(A+B)`, the same formula
since A/B→1. The fixed compact ratio condition prevents the curve
and the rounding terms from degenerating.

## 4. Sharpness for this terminal-oracle method at the endpoint

Consider a proof whose only operations are substitution on the
largest original leg and then use of the **true asymptotic rank**
of the surviving tensor in place of its border rank. This includes
repeated substitutions on that same leg: the final H is some m-plane,
and the rank credit is exactly N²−m. We do not bound methods using
other axes or direct finite border-rank information on the residual.

For each m, choose H supported inside the physical square of side
`ceil(sqrt(m))≤N`. Its AR is at most that rectangle's AR. For
`m≤K²` this is `O(K^(9/4))` by cropping within the K-cube.
For `m≥K²` at the endpoint, this differs from the right side of
(1) by at most O(N) before subtracting m: its area changes by
O(sqrt(m)), giving an O(1/sqrt(m)) log-shape change. Equation (3)
and its flat continuation `Ω=h` are uniformly Lipschitz. The
curved multiplier can grow, but the rounding error is bounded by
`O(sqrt(m) exp((4a−h)²/(16a)))=O(K²)=O(N)`:
for `d=4a−h∈[0,2a]` it is `O(K² exp(−d/2+d²/(16a)))`,
and for h≥4a it is O(sqrt(m)). This is negligible compared
with `K⁴/ln K`.

For d in [0,2a] the excess in (3), divided by K⁴/a, is

    a exp(−d) (exp(d²/(16a))−1).

On every bounded d interval it tends uniformly to `exp(−d)d²/16`.
On its remaining tail it is at most `d² exp(−7d/8)/16`,
because d²/(16a)≤d/8. The limiting maximum is at d=2 and is
`1/(4e²)`. For m≥K⁴ the unrounded excess is zero; for
m<K² the estimate above is negligible. Thus (2) attains the
sharp asymptotic excess for this **limited method**, not necessarily
for geometric border rank itself.

## Evidence and scope

See PRIOR-ART.md for the primary source comparison. The two main
external inputs are the exact rectangular exponent theorem and
classical border substitution; our argument does not independently
establish either. The local verifier checks the exact mask wrapper
and its reuse, the torus coordinate change, and the rational finite
arithmetic and closed log-shape identities. It does not extrapolate
finite checked examples to the lower bound.

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.json
