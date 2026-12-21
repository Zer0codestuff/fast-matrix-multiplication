# The exact finite golden threshold

Restrict ordinary N-square matrix multiplication to three arbitrary
k-dimensional linear subspaces, one on each mode. This package gives a
constant-size integer formula for the largest zero dimension Z_N
for **every sufficiently large N**, over every field. There are no
exceptions for sizes whose fractional golden phase is near a cutpoint.

Let τ=(√5−1)/2, q=floor(τN), B=(N−1)(q+1), and
D=(N−1)²−(N−1)q−q². For each u,v≥0 with u+v=m≤4 and
i,j in {-1,0,1,2,3}, set y=q+i and z=q+j. Evaluate

    min((N−m)y+Nu, (N−m)z+Nv, N²−yz).

Include min(B+1,B+D) as one extra candidate. The maximum is Z_N.
Every candidate has a literal triangle-free coordinate witness.

For integer 2≤δ=O(N), the minimum exact rank at Z_N+δ is

    N^[(1 + (log_N δ)/4)² + o(1)].

At Z_N+1 the rank is Θ(N) if D≥1 and Θ(min(N,1−D)) if D≤0.
More precisely, if the phase {τN} tends to τ and D≤0,
the first positive rank is exactly 1−D. For example,
N=s F_{2j}+1, s=o(F_{2j}), has exact first-positive rank
s²+1. In particular s=1 gives infinitely many square sizes
whose first nonzero rank is exactly two. The first-positive rank
exponents have all limiting values in [0,1].

- [All-size formula and junction proof](theorem/PROOF.md)
- [Generalized C5 completion and first-order profile](structure/PROOF.md)
- [Eight open phases](phases/PROOF.md)
- [Exact rank at the τ cutpoint](micro/PROOF.md)

The lower bounds allow arbitrary oblique retained subspaces.
They rely on the earlier
[retained-rank shape transfer](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/4a6179454c56bdbad92ef077305676988100f4a5/results/golden-boundary-restrictions),
not on any reduction in unrestricted matrix multiplication rank.
Primary inputs are
[Bondy et al.'s cyclic theorem](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf),
[triangle removal](https://arxiv.org/abs/1006.1300),
[Li's untwisting](https://arxiv.org/html/2611.04175v1), and
[the exact rectangular exponent](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf).

## Three dice interpretation

The same integer is the largest possible minimum of three cyclic
win counts of independent dice with N equally likely faces each.
Order their labeled faces as a word in X,Y,Z; keep an edge for
Y-before-X, Z-before-Y, or X-before-Z. No three such comparisons
can form a triangle. Conversely, for any triangle-free tripartite
graph, sort the Y-to-Z degrees r_j. Give each Y its initial Z
interval of length r_j. An X vertex that originally met s Ys and
t Zs must have t≤N−r_s: at least one of the s neighbors has
Z degree at least r_s. Place exactly r_j Zs before the j-th Y
in a word, then place each X just after its s-th Y. The new
word attains the same first two counts and at least the third.
Ties on dice can be broken without destroying an original strict
win. Thus the menu also gives the eventual optimum for the
finite, equal-face dice problem. This statement is about actual
face counts. The continuous golden bound and the dice formulation
predate it; see [Trybuła](https://doi.org/10.4064/am-5-4-321-332)
and [Savage](https://doi.org/10.1080/00029890.1994.11996968).
The balanced existence results of [Kim et al.](https://doi.org/10.37236/11918)
do not give this max-min count at each fixed common number of faces.

## Replay

Use Python's standard library. From this directory:

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    for d in structure phases micro theorem; do
      (cd "$d" && python3 -B verify.py | cmp - verified.json) || exit
    done

The checks cover the exact integer phase inequalities, fully
enumerated small zero instances, and ordered coefficient witnesses.
Proofs, not extrapolation of the fixtures, give the eventual and
asymptotic statements.
