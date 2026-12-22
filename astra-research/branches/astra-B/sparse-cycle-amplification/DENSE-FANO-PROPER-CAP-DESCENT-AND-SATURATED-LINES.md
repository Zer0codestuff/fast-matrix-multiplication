# Two exact family reductions for nonlinear Fano selectors

Setting: G=F2^L, N=2^L, arbitrary h_t linear in the three role
bits, Z_a(t)=t+h_t(a), normalized at t=0, and s_a=|S_a|.
Only the product-size bank objective is considered.

## 1. Proper-cap descent keeps the full product target

Fix a Fano line I and complementary cap H, and let P be the
physical span of the four cap supports. If P is proper, the
desired N^3 bound follows from the same statement in dimension
dim P; this avoids the weaker codimension loss in (1) of
DENSE-FANO-PAIRED-CAP-QUOTIENT-EXACT-Q32.md.

For each q∈G/P, choose t_q∈q. On that coset define an induced
selector on P with actual outputs
```
          Z_a^q(u)=Z_a(t_q+u)+Z_a(t_q),   u∈P.
```
It has form u+h^q_u(a), with h again linear in role and valued
in P. For a∈H both terms in the difference already lie in P;
for a∈I each lies in the same coset q. These are all seven
roles and hence the whole image of h^q_u is in P. For cap roles
their restricted translated support has size at most s_a.
For each line role b it has size at most m_b(q)=|S_b∩q|.
Apply the smaller theorem on every fiber:
```
          (product_{a∈H}s_a)(product_{b∈I}m_b(q)) >= |P|^3.
```
Hölder on the three line dimensions and summing q proves the
full product bound |P|^3 |G/P|^3=N^3. If P=0 the same argument
uses the trivial one-point selector. Thus every cap spans all
of G in a minimal-dimensional counterexample. In particular
this assertion is unconditional for hypothetical q64
counterexamples, because the q32 ceiling includes all smaller
dimensions: tensor a smaller violation with an independent
diagonal equality selector to lift it to q32.

An arbitrary factoring quotient with overlapping projected role
fibers does not have this proof: one would need a weighted quotient
bound. Here the three line projections are the identity and the
other four are identically zero, precisely the needed arrangement.

## 2. Saturation of four lines avoiding one role (dimensions arbitrary)

Fix a nonzero role a and pair the other six as (X_i,Y_i), i=1,2,3,
with X-roles b,c,b+c. At each t the shared increment is
U=t+Z_a(t), so Y_i=X_i+U. The four choices of an even number of Y
are Fano lines and sum to t; the odd choices sum to Z_a(t).
Assume the product of support sizes on **each** of the four
even choices equals N. Then each is a Cartesian direct
factorization: all t occur and there are exactly N entries.
In particular the true joint law in each even choice for uniform
t is independent uniform, and any mixed pair from distinct
indices occurs in some even choice and is additively direct.
The four size equalities imply |S_{X_i}|=|S_{Y_i}| separately
(positive ratios have pairwise product 1), so each odd choice
also has Cartesian product of size N.

Every *actual* odd tuple map is injective. If two t give the
same odd tuple, either their U values agree (all six entries agree,
hence t agrees) or each of the three complementary entries differs
by the same nonzero delta. But any two of their complementary
support sets form an additively direct mixed pair, which cannot
both contain a pair of elements at difference delta. Thus for
uniform t each odd tuple also has independent uniform coordinates.

It remains to show that its sum is uniform; having a full
Cartesian product alone does not imply this. For a fixed binary
character, write x_i,y_i for the normalized Fourier coefficients
of the X_i and Y_i support sets. All mixed pairs are independent,
so the pointwise equalities X_i+Y_j=Y_i+X_j and
X_i+X_j=Y_i+Y_j imply x_i y_j=y_i x_j and x_i x_j=y_i y_j.
At every nontrivial character, all four even triple products are
zero. If an odd triple product were nonzero, interchange X,Y in
two positions if needed to make it y_1 x_2 x_3≠0; the pair identity
then gives x_1 y_2≠0 and contradicts x_1 x_2 x_3=0. (The
simultaneous interchange of two positions preserves even parity
and all used pair identities.) Thus the odd sum Z_a is uniform,
so s_a=N. The product of all seven sizes is exactly N^3.

Application: at q64, if six roles have size four then the
seventh must have size 64. More generally the same works at
N=2^(3u) with six equal sizes 2^u. This eliminates the most
unbalanced potentially violating profile family, not all q64.
Neither result assumes any small doubling, Hajos tiling theorem,
polynomial selector, or tensor-rank model.
