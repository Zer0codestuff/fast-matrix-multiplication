# Deterministic output-optimal setup on a connected ultra-sparse sheet subsequence

This is a derandomization **only** for the very large sheet regime
of the uniform Word RAM theorem. It does not give deterministic
near-output setup at fixed polynomial densities. Keep its original
tower constants and w≤2^(2·10^-14 m), take
\(s=\lceil 2^{1.001m}\rceil\), and use the same connected regular
sheet masks with \(N=2^{m+s}\), \(E=NQ\), \(Q=2^m\).
There is a deterministic constructor and exact bounded-integer
algorithm with O(E) Word RAM setup plus evaluation, and
\(\Theta(Ew)\) dense-call price on the actual mask it constructs.
The finite-field packed variant remains output-optimal if the
input/output layout of that theorem is used. There is no
probability of a bad comparator or disconnected cover in this
subsequence, and no claim that the expensive deterministic cover
search fits the output budget of denser choices of s.

## 1. Exact conditional-expectation potential

Let \(N_q=2DQ|C|\) count the vertices of the small quotient D-cover.
For a rectangle of selected tagged vertices U,V with side sizes
A,B≥1 write X for its edge count and set the integer
\(z=1+\lfloor D/w\rfloor\ge2\) for large m. Associate the score
\[
           S(U,V)=
          \frac{z^X}{3^{\lceil AB/w\rceil}N_q^{8(A+B)}}.
\]
Let the potential be the sum of those scores over all nonempty
rectangles plus the indicator that the designated 6-cycle
holonomy is not a D-cycle. Under independent initial quotient
edge permutations, the same factorial moment estimate as in
the random-cover proof gives \(\mathbb E z^X\le\exp(AB/w)\),
since \(z-1\le D/w\). Therefore the expected sum of the
scores is \(<4N_q^{-14}\), while the expected indicator is
\(1-1/D\). The combined initial expectation is strictly <1.

Assign permutations one quotient edge at a time, keeping a
non-increasing exact conditional expectation. For each candidate
permutation of the next edge, every rectangle has a fixed
score denominator and numerator expectation that factors over
the remaining independent edges. An unassigned edge with l,r
selected endpoint tags contributes
\[
      \sum_{j=0}^{\min(l,r)}
       \binom{l}{j}\frac{(r)_j}{(D)_j}(z-1)^j .
\]
An assigned edge contributes its actual power of z.
The expected holonomy failure indicator is \(1-1/D\) while
one of its six edges is unassigned (the remaining independent
uniform factor gives uniform holonomy); when all are assigned
it is the actual 0/1 value. Hence the conditional expectation
is computable exactly, and some choice at each stage is no
greater than the preceding value. Final potential <1 implies
zero bad holonomy indicator and, for every rectangle,
\[
   e_q(U,V)\log z
       <(\log 3)\lceil AB/w\rceil+8(A+B)\log N_q .
\]
The usual level-set transfer to the arbitrary sheet cover is
unchanged (the ceiling's additive unit is absorbed by the
A+B term on nonempty levels before summing). The dense
row/column/output flattening charges therefore give the
sharp \(\Omega(Ew)\) comparator because
\(\log z\asymp\log N_q\asymp m\).

## 2. Why the exact constructor is paid for in this subsequence

There are at most \(2^{N_q}\) rectangles and at most \(D!\)
trial permutations at each of at most \(N_q^2\) edge assignments.
Here \(D\log D=O(N_q)\), so the count is \(2^{O(N_q)}\).
For every conditional assignment, all score fractions have a
shared integer denominator dividing
\[
         (D!)^{N_q^2}\cdot 3^{N_q^2}
                              \cdot N_q^{8N_q}.
\]
It has polynomial-in-\(N_q\) bit length. Assigned powers
never exceed \(z^{N_q^2}\); adding at most \(2^{N_q}\) numerators
adds O(N_q) bits. The entire greedy search therefore uses
\(2^{O(N_q)}\) deterministic bit operations (and at most that
many word operations), with no checking oracle.

From the uniform geometry constants,
\[
  \log_2 N_q=m+1+d_C+\ell
             \le m+1+2371.25g < 1.0002m+O(1).
\]
As \(s=\lceil2^{1.001m}\rceil\), any fixed multiple of \(N_q\)
is \(o(s)\). Thus even this exhaustive conditional-expectation
setup is \(o(E/\log N)\) on the stated subsequence. The other
geometry, tile program and fixed coefficient setup already
fits the earlier O output-size account. At this sparsity
\(Q\) is about a fixed power of \(\log N\), degree still grows,
the graph is connected, and allowed width is a positive
power of \(\log N\). No isolated padding is used.

The combinatorial geometry and shape/circuit evaluation are
the same as in the admissible randomized family. The extra-large
number of real sheet outputs pays for deterministic search;
unlike the moderate-density randomized version we do not
pretend this cover-verification work is inexpensive in m alone.
