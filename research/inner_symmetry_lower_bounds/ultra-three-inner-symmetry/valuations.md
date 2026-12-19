# Faster transitive rational formulas require growing prime-power denominators

The characteristic obstruction has an arithmetic version before reduction.
Let n=ℓ^k for a prime ℓ and consider MM(m,n,p) over Q. Assume a transitive
permutation group on the shared coordinates preserves the projective term
support. Write each nonzero simple term as

    w_i U_i ⊗ V_i ⊗ W_i

with the three coefficient vectors **primitive integers** and w_i rational.
This normalization fixes |w_i| independently of how the original factors
were scaled. Put d_i=max(0,−v_ℓ(w_i)) and D=max_i d_i. Then

    r ℓ^D ≥ m n p.                                                      (1)

If actual weighted terms are permuted, there is the stronger bound

    Σ_i ℓ^{d_i} ≥ m n p.                                                 (2)

In particular, at n×n square sizes n=ℓ^k, a transitive rational family
with r≤n^{τ+o(1)}, τ<3, must contain normalized weights whose ℓ-primary
denominator is ≥n^{3−τ−o(1)}. A single fixed denominator independent
of scale cannot deliver a subcubic family. This rules out universal integer
transitive algorithms beating the naive count at all prime-power widths.
It does not bar genuinely nonsymmetric integral algorithms, and does not
identify the optimal tradeoff at a fixed allowed denominator.

## Proof

Choose a transitive Sylow ℓ-subgroup P as in [modular-transitivity.md](modular-transitivity.md).
Consider an orbit O of active projective term lines under P, length
L=ℓ^a, with stabilizer H in P. For any one of the n coordinate positions
x, its H-orbit has size

    |H|/|H∩P_x| ≥ (|P|/L)/(|P|/n)=n/L.

These orbit sizes are all powers of ℓ. For any fixed term line in O,
permuting its primitive first-input vector U by an element of H gives
either +U or −U. If any element gives −U, every row sum of U is zero
over Q, because permutations preserve row sums. Otherwise each row
is constant on H-orbits of the shared coordinates. Every row sum of U
is therefore divisible by ℓ^{max(k−a,0)}. This conclusion is independent
of the chosen representative. The same proof applies to the second factor,
although only the first will be needed.

Specialize A to have all columns equal and B to have only its index-zero
row nonzero. The target becomes an m by p outer product, with an mp-square
identity output flattening after permutation. For a term in O, the
coefficients of its restricted first input are the row sums just bounded;
the remaining primitive factors are integral. With d_O=max_{i in O} d_i,
if a+d_O<k then **every component** of this orbit's contribution lies in
ℓ Z_(ℓ), where Z_(ℓ) allows denominators coprime to ℓ. Delete all such
orbits. The remaining aggregate is integral over Z_(ℓ), even if some of
its individual terms have poles: it equals the integer target minus the
deleted aggregate. Its output flattening reduces to the identity mod ℓ,
so its rank over Q is at least mp.

Each remaining orbit contributes at most one to that flattening rank:
all its output factors are in one line. Consequently at least mp orbits
satisfy a+d_O≥k, and each has |O|ℓ^{d_O}≥n. Summing yields
rℓ^D≥mnp, even with arbitrary scalar weights or repeated terms.
For literally permuted weighted terms, the multiset of primitive scalar
magnitudes is identical at every line in a projective orbit. In particular
every line there has at least one summand of exponent d_O, including when
repeated terms occur. This yields (2).

Two useful refinements hold without literal weight invariance. The
number of *distinct* orbits whose length is <n but which contain an
ℓ-denominator must be at least ceil((mnp−r)/(n−1)) whenever r<mnp:
if s such orbits are used, mp useful orbits cost at least
(mp−s)n+s lines. With known D>0 one can replace the denominator n−1
by n−n/ℓ^{min(D,k)} because each useful small orbit needs at least
max(1,n/ℓ^D) lines. These are counts of denominator-bearing orbits, not
of independent entries of a matrix.

For (2), when every denominator exponent is ≤1, the number of terms
with an ℓ-pole is at least ceil((mnp−r)/(ℓ−1)). The count includes
projectively normalized *weights*, not denominators printed in one
particular arrangement of factor matrices. Physical changes of basis
can change the weights; if the transformed presentation is still
transitive under ordinary coordinate permutations it obeys the same test.

The [4×32 by 32×4 witness](truncated32-factors.json) uses 436 terms,
compared with 512 needed at ℓ=2 when D=0; (1) requires D≥1 and the
construction uses D=3. The 2×8 by 8×2 example has 30 rather than 32.
Neither finite example is asserted to minimize D. Run
`python3 -B valuation_test.py | cmp - valuation-audit.json` to check
the arithmetic on both original-coordinate proofs and all ternary
first-input vectors of the eight-point cyclic and dihedral actions.
