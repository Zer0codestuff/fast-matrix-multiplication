# An exact symmetric border bound of 42 for the skew CW4 square

Let $S$ be the alternating three-tensor on five coordinates with oriented
triples $(0,1,3)$ and $(0,2,4)$, extended by permutation signs and zero
elsewhere. Set $T=S\boxtimes S$, grouping each ordered pair of coordinates
$(i,j)$ as $5i+j$. The resulting symmetric tensor has 144 ordered support
entries in 24 permutation orbits.

**Theorem.** Over an algebraically closed field of characteristic zero or
two, every symmetric tensor supported on these 24 orbits belongs to the
Zariski closure of sums of 42 literal cubes $x^{\otimes 3}$. Its 24
coefficients can be chosen independently, including zeros. In particular
the symmetric and unrestricted geometric border ranks of $T$ are at
most 42 over $\mathbb C$.

[Conner, Huang and Landsberg, Theorems 1.4 and 4.1 and Section 9](https://people.tamu.edu/~jml/CHLlaser5-6-21.pdf)
reported a starred numerical upper bound of 42 and an unrestricted lower
bound of 39. The proof here certifies the upper count using a different
decomposition. The exact value remains open in the interval $[39,42]$
on this evidence. The [single-copy calculation](../twisted-coppersmith-winograd/README.md)
gives 8 over $\mathbb C$, so 42 is strictly below its square 64. These
are border statements. No exact ordinary rank, field of rational
decomposition or new matrix multiplication exponent follows.

## Weighted coordinates

Use the 25 integers $w_i$ in [certificate.json](certificate.json).
Consider the following polynomial map over the integers on a matrix of
42 columns $X=(x_{is})$ of height 25.

$$
C(X)_{ijk}=\sum_{s=1}^{42} x_{is}x_{js}x_{ks},
\qquad i\le j\le k,\qquad w_i+w_j+w_k\le0 .
$$

There are 630 negative-weight triples and 24 weight-zero triples. The
latter are exactly the sorted support of $T$. Coordinates are tensor
entries, so no multinomial coefficients occur.

Suppose $C(X)$ vanishes in negative weight and takes the prescribed
values in weight zero. Replace every $x_{is}$ by $\lambda^{w_i}x_{is}$
and sum the corresponding cubes. All negative powers cancel, the constant
term is the desired tensor, and every remaining term tends to zero.
Thus any such solution suffices.

## A regular point with 42 columns

The certificate stores a $25\times 42$ matrix over
$k=\mathbb F_2[z]/(z^8+z^4+z^3+z^2+1)$, with bit $i$ the coefficient
of $z^i$. Denote this matrix by $X_*$. The following two identities
are verified by exact arithmetic.

1. $C(X_*)$ is the reduction of the 654 selected entries of $T$.
2. The $654\times 1050$ Jacobian $D C(X_*)$ has row rank 654 over $k$.

For the derivative, vary each of the three positions separately and
add the contributions even if indices repeat. The rank calculation
uses the original 42 columns directly.

One way to find such a point starts with the grouped product of two
six-column characteristic-two frames. For six disjoint pairs of
columns $u,v$ replace the pair by the three columns $u+\theta v$
as $\theta$ runs through the cube roots of unity of $k$. The sum
of their cubes is $u^{\otimes3}+v^{\otimes3}$ because the two mixed
coefficient sums vanish and $3=1$ in $k$. The extra mixed tangent
directions can increase the Jacobian rank. The proof only needs the
final matrix and the two identities above.

## From the finite witness to geometric border rank

In characteristic zero, prescribe **any** 24 odd integers as weight-zero
entries and put zero in negative weight. Write $c$ for the resulting
vector. Its reduction always agrees with $C(X_*)$. Work over the ring

$$
A=\mathbb Z_2[z]/(z^8+z^4+z^3+z^2+1).
$$

It is finite free and complete over the 2-adic integers, with residue
field $k$. Start with any integral lift $X_1$ of $X_*$. If
$C(X_j)\equiv c\pmod{2^j}$, solve the linear equations

$$
D C(X_*)Y_j=(c-C(X_j))/2^j\bmod 2
$$

over $k$, which is possible by full row rank. Set
$X_{j+1}=X_j+2^j\widetilde Y_j$ for any lift of the correction.
Taylor expansion proves the next congruence since $2j\ge j+1$.
Completeness gives an exact solution over $A$.

The polynomial equations over $\mathbb Q$ therefore generate a proper
ideal, by mapping to the nonzero algebra $A[1/2]$. Over any algebraically
closed field of characteristic zero the ideal remains proper by field
extension, so it has a point by the Nullstellensatz. This gives the
required 42-term Laurent degeneration for every odd integral choice,
including the signs of $T$. The odd integer grid is Zariski dense in
the 24-dimensional coefficient space, and the border rank condition
is closed. This proves the full characteristic-zero statement.

In characteristic two extend $k$ to its algebraic closure. Fix all
but 654 variables at the witness, choosing the remaining ones to give
a nonsingular Jacobian minor. The resulting map is étale at the
witness, so its image contains an open neighborhood of $C(X_*)$.
Intersect with the linear subspace of zero negative coordinates.
This intersection is nonempty and open in that subspace. Apply the
same Laurent construction there and take its Zariski closure.
Field extension gives the assertion over every algebraically closed
field of characteristic two.

## Reproduction

Run the following command here with Python 3.10 or later and standard
library only.

~~~sh
python3 -B verify.py | diff -u verified.txt -
~~~

The [verifier](verify.py) reconstructs the target and weights, checks
the field representation, solves the derivative systems and independently
multiplies polynomials over the integers modulo 4, 8 and 16 to test
three steps of the signed lift. It verifies all 654 equations modulo 16.
The full-rank identity, together with the argument above, proves
existence at every precision.
