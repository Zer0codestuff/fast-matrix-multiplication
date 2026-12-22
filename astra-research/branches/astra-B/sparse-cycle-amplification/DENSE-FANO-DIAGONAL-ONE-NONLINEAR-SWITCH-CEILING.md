# One arbitrary scalar switch cannot improve any diagonal Fano selector

Let T take values in G=F2^L, and let E be a binary random variable,
with **any** joint law. Give each physical coordinate i a nonzero
binary role linear functional f_i:F2^3→F2. Let L_a keep coordinate i
when f_i(a)=0, and otherwise zero it. Let v(a)∈G be any linear
function of a. Then the seven selected roles
```
                 Z_a = L_a T + v(a) E     (a≠0)
```
always satisfy sum_a H(Z_a)≥3H(T). In particular no nonuniform
nor full-label entropy/support violation can come from an arbitrary
single nonlinear Boolean switch E=e(T) attached to a diagonal
selector, regardless of T dimension, chosen directions, or e.
This is not a classification of multiple switches or general
non-diagonal nonlinear selectors.

## 1. Global-rank branch (three or more exposed roles)

An exposed role means v(a)∉im L_a. Treat the seven outputs as
linear maps on the full ambient source (T,E). Let S be any source
subspace. If S does not contain the vertical E-axis, projection
to T is injective on S. On its projected subspace P, E is a linear
function of T, so the role maps form an affine matrix pencil
in a with inclusion at a=0. The determinant multiplicity argument
of DENSE-FANO-LINEAR-EQUALITY-ENTROPY-MIXTURES.md gives
sum rank(Z_a|S)≥3 dim S.

Otherwise S=P×F2 for some P⊂G. Bare L_a on P already have sum
of ranks at least 3dim P by the same rank bound. On every
exposed role adding the vertical column v(a) increases its rank
by one, since L_a(P)⊂im L_a. Thus if at least three roles are
exposed we have the full rank inequality sum rank(Z_a|S)≥3dim S
for *every* S.

Here is a short self-contained passage from rank to entropy on a
finite binary vector space, for any nonnegative weights c_i.
Minimize Φ(X)=sum_i c_i H(B_i X)−H(X) over input laws and among
the minimizers take one of highest entropy. For an independent
copy Y set S'=X+Y. The chain rule and conditioning give, term
by term,
```
  H(X)+H(Y) = H(S')+H(Y|S'),
  H(B_i X)+H(B_i Y) =
       H(B_i S')+H(B_i Y | B_i S')
    ≥  H(B_i S')+H(B_i Y | S').
```
It follows that 2Φ(X)≥Φ(S')+E[Φ(Y|S')], where the conditional
Φ is evaluated at a conditional law. Each term is at least the
global minimum, so S' is also a minimizer. H(S')≥H(X) by
conditioning on Y; by maximality H(S')=H(X). Thus S' is
independent of Y, and X's law is invariant under every difference
of two support values of Y (the support of X). That forces X
to be uniform on its affine span. The rank inequality for that
span now gives Φ(X)≥0. This proves the claimed finite rank-to-
entropy principle. Apply it here with all c_i=1/3 to conclude
sum H(Z_a)≥3H(T,E)≥3H(T).

## 2. Exactly two exposed roles force a two-block form

If v=0 the result is the bare linear case. Otherwise some
coordinate linear component g_i(a)=v_i(a) is nonzero.
It exposes each role with f_i(a)=g_i(a)=1. If g_i=f_i this
has four elements, otherwise two. Thus the remaining case has
exactly two exposed roles b,c, and for **each** nonzero
component g_i the exposure set is exactly {b,c}. There are
precisely two linear functionals with f(b)=f(c)=1, since b,c
are independent binary vectors. Call these two functionals
f,g. Therefore every active coordinate with f_i=f has
g_i=g, and conversely every active coordinate with f_i=g has
g_i=f. All other physical coordinate blocks have no switch.

Let A and B be the entire coordinate blocks with normals f
and g (either switch direction can be zero), and W comprise
the rest. At role type (f(a),g(a))=(0,0) the pair A,B is
unchanged; there is one such nonzero role. In types (0,1) and
(1,0) there are two roles each, revealing A+v_A E or B+v_B E,
respectively. The two (1,1) roles reveal E from the switched
pair of blocks, since at least one switch direction is nonzero.
These statements concern the active block outputs and do not
assume orthogonality or independence of the variables.

The W projections are unperturbed and retain each W coordinate
in exactly three roles, so by Shearer's inequality their
marginal entropies sum to at least 3H(W). For the remaining
conditional contributions of A and B in each role, replacing
conditioning on the retained W projection by full W can
only decrease them. Their resulting sum equals
```
  H(A,B|W)+2H(A+v_A E|W)+2H(B+v_B E|W)+2H(E|W).
```
The three last variables together are an invertible linear
change of (A,B,E). Conditional subadditivity therefore makes
the above at least H(A,B|W)+2H(A,B,E|W)≥3H(A,B|W).
Combining with the W account proves the theorem.
