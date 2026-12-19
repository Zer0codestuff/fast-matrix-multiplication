# Signed-weight implicit canceling over the integers

We obtain an exact, division-free 15,113-product decomposition of ordinary
32×32 matrix multiplication. The older 16,807-product recursive Strassen
benchmark is 1,694 higher. This is not a rational-rank improvement.
Pan's 1982 implicit-canceling count is already 15,113 at this size, and
more recent rational algorithms use fewer products. What changes here is
the coefficient ring: every term has integer coefficients, so the same
tensor formula works without division in every characteristic and over
associative rings. No claim is made about runtime or absolute priority.

## Construction and general bound

Let n=2(d-1), with d odd and d≥3. Choose d weights w_i=±1 with sum S=1,
and choose an anchor s of weight +1. The target dimension n is divisible
by four. Set W=diag(w_i). In one fine block let E have columns
e_j-w_j e_s, for j≠s. Let row j of P be w_j e_j^T−1^T. Then exactly

    w^T E = 0,    P w = 0,    P W E = I.

Use two identical fine blocks in E, P and W, denoted E₂, P₂, W₂. For the
new ambient matrices X*=E₂ X P₂, each fine block has weighted row and
column sums zero. The weighted ambient trace is the requested original
trace, since

    tr(W₂ A* W₂ B* W₂ C*) = tr(ABC).

This use of trace is an identity of the commutative polynomial book-
keeping variables. Equality of every Brent coefficient then gives the
ordinary, noncommutative bilinear formula in its fixed A-then-B order.

## Positive copy continuation

Start from Pan's 1982 implicit-canceling identity in the explicit
notation of Schwartz and Zwecher, Appendix B, before their local
recombination. With D unweighted macro vertices it consists of symmetric
same-fine aggregates, the mixed fine aggregates, and the negative local
2×2 traces. The output depends only on the row/column-balanced ambient
matrices. In the local traces the unmodified coefficient is −D; the
diagonal correction is +9 times the two pure diagonal monomials. This
last description follows by expanding the local gamma scaling,
gamma=1−9/D, from their equations (2) and (3): the two terms containing
1/gamma each contain a cancelling gamma, and only the all-zero and
all-one fine-index triples acquire gamma.

Temporarily use positive integer weights w_i, and replace each macro
vertex i by w_i identical copies. The original balancing conditions
become weighted balancing in the smaller blocks. For the mixed
aggregate, the copy count for every ordered triple is w_i w_j w_k.
For the symmetric aggregate there is one product for each orientation
of a distinct-label triple, and one for each two-equal multiset.
For a two-equal macro multiset i,i,j the copy count is
(2 binom(w_i,2)+w_i)w_j=w_i²w_j. For i,i,i it is
2 binom(w_i,3)+w_i(w_i−1)=(w_i³−w_i)/3. The latter vanishes at each
signed weight, so no fractional symmetric coefficients survive.

The original local correction over distinct macro labels i,j is
−S w_i w_j times the same signed and transposed 2×2 trace Q₁. Over
a coincident macro vertex i, distinct copy pairs and identical copies
together contribute −S w_i² Q₁ plus 9w_i times the two pure diagonal
monomials. Thus the local expressions have polynomial dependence on
the formal weights. For this continuation, retain w_s=1 and parameterize
arbitrary weighted-balanced matrices by the independent nonanchor block,
filling its last row and column by negative weighted sums. This makes
the whole identity coefficientwise polynomial in the remaining w_i.
It holds for every positive integer assignment except at most finitely
many whole sum levels where an intermediate source formula is undefined;
checking any sufficiently large positive grid suffices. It therefore
holds at the signed weights used here. The signed display of E and P is
introduced only now; it is not asserted for arbitrary positive weights.

## Seven integer terms on each diagonal

Since S=1 and w_i²=1 the coincident macro correction is −Q_gamma
with gamma=1−9w_i, either −8 or 10. In ordinary 2×2 positions its three
factor scalings are A00→gamma A00, B01→B01/gamma, C11→gamma C11,
with the fixed sign and transpose maps of the original correction.
Standard Strassen uses B01 in exactly two products. In one, the A
factor is A00; in the other, the C trace factor is C11. Move the
associated gamma to the divided B linear form, giving e.g.
B01−gamma B11 or gamma B00+B01. Every factor then has integer
coefficients. The remaining five terms are integral directly. The
constructor checks the complete unscaled 2×2 identity first.

The product count is

    2(d³−d)/3 + 2d³ + 7d²
      = n³/3 + 15 n²/4 + 32 n/3 + 9.

This is the classical Pan count, realized here without dividing by
d, 2, or any other integer. It gives 36,133 at n=44 and a recursive
integer-coefficient base exponent log(36133)/log(44)≈2.773372.
That is an explicit base exponent, not a claim about the global
asymptotic exponent or best algorithm over arbitrary rings.

## Replay and scope

The formula uses FMMQ1: U and V consume row-major A and B; W is the
row-major coefficient array for C in tr(ABC), so the output is W
transposed. Every term's rational header has denominator 1.

    # From the repository root, using a fresh output directory:
    P="$PWD/astra-research/branches/ultra-five-square-lifting/integral-lita"
    mkdir -p .local/pan-output && cd .local/pan-output
    c++ -O3 -std=c++20 "$P/verify_brent_signed.cpp" -o verify
    python3 -B "$P/signed_pan7.py" 32
    gzip -dc ordinary-32-r15113-signed-pan7-Z.fmm.gz | ./verify

Use a fresh output directory or preserve the checkpoint since the
constructor deliberately refuses to overwrite a formula. The standalone
generator uses only Python's standard library. For the two larger sizes
substitute 44 or 64 for 32 and 36133 or 103433 for 15113. The hashes in
the root manifest are for the original compressed files; gzip headers
can differ even if the decompressed bytes match.

The signed verifier first certifies the complete normalized term
multiset under swap and cycle generators of each sign class. It then
evaluates one coefficient per simultaneous coarse-index permutation
orbit with exact bounded integer arithmetic. Falling-factorial orbit
multiplicities sum to n⁶, and the number of nonzero coefficients to n³.
This is exhaustive, not randomly sampled. Three noncommuting 2×2-block
checks are supplemental. The 8³ diagnostic and the 32³ endpoint both
pass. Other endpoint logs are separate artifacts.

An alternative uncompressed diagonal gives n/2+1 more products
(script signed_pan.py). A bounded 40 million integer rewrites of
the two compact 9-product diagonal correction packets found no
8-product replacement; this is a search report, not a lower bound.

## Previous work used for comparison

- Victor Pan, *Trilinear aggregating with implicit canceling for a new
  acceleration of matrix multiplication* (1982),
  https://doi.org/10.1016/0898-1221(82)90037-2.
- Oded Schwartz and Eyal Zwecher, *Towards Faster Feasible Matrix
  Multiplication by Trilinear Aggregation*, equations (2) and (3),
  Appendix B and Table 1, https://arxiv.org/html/2508.01748v1.
  Their displayed completion uses 1/d, while their mixed diagonal
  recombination includes gamma reciprocals. A rational result is
  not evidence of an integer coefficient result.
- Kirill Khoruzhii's LITA primary catalogue,
  https://github.com/khoruzhii/lita, and Antoine Tilloy's explicit
  rational catalogue https://github.com/AntoineTilloy/explicit-matmul-schemes.
  These offer better rational square bounds and do not compete on
  integral coefficients as published.
- The signed-weight count is novel relative to the audited integer
  catalogue closure and distinct from Pan's and Schwartz–Zwecher's
  displayed coefficient constructions. Historical priority remains
  scoped to audited sources, not a universal negative claim.

