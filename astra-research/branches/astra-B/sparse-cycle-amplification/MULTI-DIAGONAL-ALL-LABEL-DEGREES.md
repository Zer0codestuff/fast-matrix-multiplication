# Separate extension: leading 1 for all degrees, including binary labels

For every fixed prime p, as h→∞ and q=p^h, the width-two
affine-incidence mask has ordinary exact signed-ternary algorithms
with (q³+O_p(q³·log log h/log h)) data products over every
associative unital ring. This extends the *label fields* to arbitrary
degrees, even p=2. The faster square-order error estimate in
MULTI-DIAGONAL-INCIDENCE-THEOREM.md is not replaced when it applies.
The exact ordered product tape is the same many-diagonal tape.

## 1. A coefficient-reversal map linear on many small directions

Choose a nonzero primitive field generator θ of F_q over F_p, and
let f reverse the h coefficients in the polynomial basis, so that
(f(z)=θ^{h-1}Z(θ^{-1})) for the degree<h polynomial representing z.
Choose a positive integer d with 2d−2<h and put k=p^d. Let V be the
subspace of labels (lambda=Q(θ+θ^{-1})) with deg Q<d.
Evaluation is injective on these Q: for deg Q=e use
(t^e Q(t+t^{-1})), a nonzero polynomial of degree 2e<h, so it
cannot vanish at θ. Thus |V|=k.

Restrict possible directions s to those represented by
(Z(t)=t^{d-1}U(t)) with deg U<h−2(d−1). For s in this restricted
space and every (lambda∈V), (f(lambda s)=lambda f(s)):
the formal product (Q(t+t^{-1}) Z(t)) is a polynomial with all
powers between 0 and h−1 because of the two margins. Therefore
no modular polynomial reduction occurs before applying reversal;
the factor (Q(t+t^{-1})) is invariant under t↔t^{-1}.
Consequently f is affine with slope f(s)/s on every coset a0+sV
for s≠0, even when V is not a subfield.

By the norm bound of REVERSAL-NORM-DUAL-BANKS-THEOREM.md,
the number of possible values of (s f(s)) in this restricted set
is (O_p(p^{h'}/sqrt{h'})), where (h'=h-2(d-1)).
Indeed (s f(s)=θ^{h-1}U(θ)U(θ^{-1})); the initial power t^(d−1)
cancels from the Laurent norm, and the degree bound is h'.
The counting proof of that theorem includes p=2. Since there are
(p^{h'}−1) nonzero directions, some fixed nonzero D0 occurs on
(Omega_p(sqrt{h'})) directions. Fix this fiber.

## 2. Punctured direction sets are disjoint

For any target type t, the sets (t+f(s)V^*) with s in this fiber
are disjoint up to identical sets for s and −s. If a collision gives
(f(s)lambda=f(s')lambda'), use §1 to write
(f(slambda)=f(s'lambda')), hence (slambda=s'lambda').
Multiply the two equalities to get
(D0·lambda^2=D0·(lambda')^2), so (lambda'=pmlambda) and
s'=±s (one trivial sign class in characteristic 2). Thus every t
has (Omega_p(sqrt{h'})) disjoint candidate punctured sets.

Choose Bernoulli density (ρ=h^{-1/(8(k-1))}) on a set S of
correction types. For a fixed t one candidate set has probability
(ρ^{k-1}=h^{-1/8}) of lying in S. If h'=Θ(h), the chance of
being a *bad* type with no candidate is (O(exp(-c_p h^{3/8}))).
One need not union bound over q types. Markov on the total bad-type
count and separately on |S| gives one S with
(|S|≤3ρq) and at most (O_p(qexp(-c_p h^{3/8}))) bad types.
The constructed circuit is exact for every data input. After choosing
S, good types and witness directions are checked by finite search;
all bad types use the classical algorithm. An efficient conditional-
expectation variant may assign one membership bit at a time using
the disjoint candidate families to compute conditional bad counts.

## 3. Cover and offset without any label division by two

For a good type t, partition into cosets a0+sV. Set
a_i=a0+sλ_i and (x_i=f(a_i)+t=x_0+f(s)lambda_i).
For each β set (b_i=β-s x_0lambda_i), and define
(y_i=a_i x_i+b_i). These matchings again give all q intercepts
at each good diagonal quotient position exactly once. For i≠j,

    x_j−f(a_i)=t+f(s)(λ_j−λ_i) ∈ S,
    y_j−a_i x_j−b_i
      =(a_j−a_i)x_j+(b_j−b_i)
      =D0·(λ_j−λ_i)λ_j.

The latter values are in one fixed D set of size at most k², possibly
including zero. A cross pair can then be another desired output,
which does not matter: its H0,H1 values are products of raw inputs,
never values read back from another output. The private matchings do
not repeat diagonal outputs. No division in the label field is needed
for this offset formula, so characteristic 2 causes no exception.

Total correction pool ≤q²|S|k² and uses two products per pair.
Good-type diagonals use k+1 private gates per k; bad-type diagonals
cost at most 2q² times their count. Set k to the greatest power of p
not exceeding (log h/(40log log h)), for h sufficiently large.
Then (k=Θ_p(log h/log log h)), h'=Θ(h), and
(ρ≤(log h)^{-5}), so (|S|k²/q=o(1/k)).
The ordinary exact bound follows. This conclusion requires the
upper norm estimate but not a lower or injectivity of its evaluation.
The optimal leading constant for each fixed p is still certified by
the q³ output flattening lower over fields.
