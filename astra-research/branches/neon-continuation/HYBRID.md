# The price of stability when seven-product recursion can stop early

## Main result

Consider exact real recursive multiplication at side $N=2^L$. A node
may use any exact seven-product formula on two by two blocks, or classical
eight-product multiplication. Choices may vary by node and size, before
the inputs are known. Allow independent relative perturbations and count
the absolute first-order output error in **spectral norm** on the two
**Frobenius unit balls**, as in [the pure-tree theorem](SCHATTEN.md).
Call this coefficient $D$. Let $R$ be the number of bilinear leaf products.
Multiplications by fixed coefficients are accounted for separately.

With exactly $7^L$ products the optimal exponent of $D$ is one. But
with at most $7^L+\lfloor 7^L/L\rfloor$ products the optimal exponent is

$$
\boxed{\beta=\frac{\log_2(8/7)}{s}=0.678224648377\ldots},
\qquad 2^s+6\left(\frac8{3\sqrt3}\right)^s=8 . \tag{1}
$$

The positive root is unique. The extra fraction of bilinear products
tends to zero. The upper algorithm can also match standard Strassen's
**leading total scalar arithmetic count** $7\cdot 7^L+o(7^L)$, including
linear operations. The proof gives a deterministic rule, with dyadic
coefficients available. It does not show a runtime or IEEE accuracy gain.

More generally, for a given integer budget $7^L\le R_{\max}\le8^L$,
the algorithm attains the best possible $D$ up to a polynomial in $L$.
Even the exponent of the **additive** excess budget matters.
For example allowing only $N^2$ extra products gives optimal exponent
about $0.84961$. A full formula appears in Section 5.

The lower bounds also allow any number of products at a fallback node
if every output factor at that node has matrix rank one. This includes
changes of basis of classical multiplication. We do not allow arbitrary
eight-product formulas with higher-rank output factors in this extension.
The comparison is within the specified tree class. It does not lower
bound all algorithms of the same arithmetic complexity.

## 1. Local costs

Use the trace convention and the [perturbation model](SCHATTEN.md#model).
Give a term with legs $U,V,W$ the cost

$$
c=\|U\|_F\|V\|_F\|W\|_{\rm op}.
$$

Delete zero terms. Let $c_p$ be the product along a prefix $p$.
Then $D\ge c_p$ for **every** prefix. Perturb all leaves under $p$
by the same unit derivative and nothing else. The whole suffix now
contributes the exact product on the encoded operands. Tensor unit
optimizers of the two prefix forms with compatible matrix units in
the suffix. Their norms remain one, giving the asserted response.
In particular $D\ge1$ even with redundant products.

At a seven-product node one term has cost at least two by the
[determinant argument](SCHATTEN.md#1-one-leaf-gives-the-universal-lower-bound).
The six others satisfy

$$
\left(\prod_{i=1}^6 c_i\right)^{1/6}\ge a,
\qquad a=8/(3\sqrt3). \tag{2}
$$

Here is a short derivation. Use the same
[de Groote classification](https://arxiv.org/pdf/1610.08364#page=3).
Write the three changes of basis as $P,Q,T$, acting by
$U\mapsto PUQ^{-1}, V\mapsto QVT^{-1}, W\mapsto TWP^{-1}$.
On the six noncentral terms all legs have rank one, so the operator
and Frobenius norms of each leg agree. Permuting or transposing legs
does not affect the products in (2). For each basis $P$ with columns
$x,y$, put $d=|\det P|$ and $J(P)=\|x\|\|y\|\|x-y\|$, using Euclidean
lengths. In the six standard terms the left vectors on a leg are
$e_1,e_2,e_1-e_2$ twice each up to signs, and the right vectors are
$e_1,e_2,e_1+e_2$ twice each up to signs. The contributions from $P$
and its inverse transpose on the adjacent leg therefore multiply to
$J(P)^4/d^6$. The inverse-transpose lengths are the same three lengths
in a different order divided by $d$.

For completeness $J(P)^2/d^3\ge 8/(3\sqrt3)$ also over complex bases.
Set $u=\|x\|,v=\|y\|,z=|x^*y|/(uv)<1$. Use
$\|x-y\|^2\ge2uv(1-z)$ and $d^2=u^2v^2(1-z^2)$. The ratio is at least
$2/\sqrt{(1-z)(1+z)^3}$, minimized at $z=1/2$. Multiply over all
three bases to obtain (2). The equilateral choice below is related
to the Frobenius growth minimizer of
[Dumas, Pernet and Sedoglavic, Equation (98)](https://arxiv.org/pdf/2506.19405#page=29).
The geometric mean is used here to control arbitrary convex functions
of log cost.

**Fallback.** Classical nodes have eight unit costs. More generally
when all output factors have rank one, $\sum_i\min(1,c_i)\ge8$.
Flatten the matrix multiplication tensor by grouping both $U$ indices
and the $k$ index of $W$ against both $V$ indices and the $i$ index of
$W$. Reorder the triples to get $I_8$. Each term becomes a rank-one
matrix of operator and nuclear norm $c_i$. Remove all terms of cost at
least one, say $b$ of them. The residual acts as identity on a subspace
of dimension at least $8-b$ by taking their common kernel. Its nuclear
norm is at least $8-b$ and at most the sum of the remaining costs.

## 2. The leading exponent

At every node $\sum_i c_i^s\ge8$, by (1), (2), AM-GM and the fallback
bound, since $0<s<1$. Iteration gives the finite inequality

$$
R D^s\ \ge\ \sum_{\pi\ \mathrm{leaf}}c_\pi^s\ \ge\ 8^L . \tag{3}
$$

For the construction, conjugate all three legs of standard Strassen
by the same matrix

$$
P=\begin{pmatrix}1&1/2\\0&\sqrt3/2\end{pmatrix}.
$$

The identity term stays fixed. Each other matrix has rank one and
Frobenius norm $2/\sqrt3$. The seven costs are precisely $2,a,\ldots,a$.
Use signed permutations as in Section 3, preserving these costs.
As soon as a prefix cost reaches a threshold $T\ge1$, use classical
multiplication throughout its remaining subtree. Every prefix then
has cost at most $2T$. The stopping prefixes are disjoint, and their
weights $c_p^s/8^{|p|}$ sum to at most one by the equality at each
equilateral node. Thus

$$
R-7^L\le\sum_{p\ \mathrm{stopped}}8^{L-|p|}
\le 8^L/T^s . \tag{4}
$$

For any positive excess allowance $E$ take $T=(8^L/E)^{1/s}$.
Together with the $D\le T\operatorname{poly}(L)$ estimate below,
this proves (1) when $E=\lfloor 7^L/L\rfloor$. For $7<\rho\le8$,
a budget $\lfloor\rho^L\rfloor$ gives the corresponding sharp
exponent $\log_2(8/\rho)/s$. The exact budget $7^L$ is a separate
endpoint.

## 3. From individual path costs to the entire perturbed computation

Apply the [projection construction](SCHATTEN.md#2-a-pair-of-projections)
to the **full** equilateral tree before stopping. The central output
leg is the identity and all other output legs have rank one. Thus
each normalized projection family still has ranks $2,1,1,1,1,1,1$
and its local sum still averages to $I_8$ under signed permutations.
Use the [deterministic trace rule](SCHATTEN.md#3-choosing-all-orientations-deterministically)
with a constant number of resets. For every prefix depth $h\le L$ the
norm of the sum of projection products is polynomial in $L$.

Replacing subtrees at stopping prefixes keeps this property. At a
classical node the eight projections in either family sum **exactly**
to $I_8$, since they are the eight coordinate projectors. For a fixed
depth $h$, the still active part is a positive subsum of the full
equilateral sum. The part that stopped at depth $j\le h$ is a positive
subsum of the full depth-$j$ sum tensored with identity through the
remaining digits. There are at most $L+1$ groups. Their combined norm
is still polynomial in $L$.

In the proof of [the common-input estimate](SCHATTEN.md#why-these-sums-control-a-common-pair-of-inputs)
the normalization $2^h$ becomes $\max_{|p|=h}c_p$. The same
Cauchy-Schwarz argument with the two projection families bounds the
sum of absolute trilinear contributions at every depth by
$2T\operatorname{poly}(L)$ on two Frobenius balls and a nuclear ball.

The transformed local formulas can have more additions and constant
multiplications. Use direct fixed-size linear encoders and decoders.
Their first derivatives have uniformly bounded coefficients, since
the coefficients are bounded and the number of local operations is
bounded. To see the effect on the full product, group derivatives by
node **level**. For level $h+1$ keep the top $h$ levels and all
descendants exact. Fix the three suffix indices below that level and
the three local coordinate digits on the legs. At each depth-$h$
parent the remaining local derivative is a scalar with bounded
magnitude multiplying the product of the three corresponding prefix
forms. This follows by expanding the local linear circuits and using
the exact suffix dot product. The coefficients may depend on the
parent and suffix indices. The absolute prefix estimate allows them
to vary independently. Sum the at most $4^3$ digit triples and use
the [slice norm argument](SCHATTEN.md#4-the-internal-additions)
for the remaining suffix indices. Leaf derivatives satisfy the same
estimate directly. Summing levels gives $D\le T\operatorname{poly}(L)$.

### Dyadic version and scalar work

The thresholds can use the ideal costs even when the algorithm uses
a rational kernel. Put $u=(4/3)^{1/4}$, let $U(b)$ be a unit upper
triangular shear and $V(b)=U(b)^T$. Up to a common scalar the desired
basis equals

$$
U(u-1)V(1)U(1/u-1)V(-u)U(1/2)
=\operatorname{diag}(u,1/u)U(1/2).
$$

Round $u$ and $1/u$ down on a dyadic grid of spacing $O((L+1)^{-2})$.
The determinant stays one, so the inverse and the local coefficients
are dyadic too. The identity term stays fixed. The other costs are
$a(1+O((L+1)^{-2}))$ by bounded derivatives near the limit basis.
Hence a whole prefix costs at most a constant times its ideal cost.
The projection averages are exact for the rounded formula. Its
rational projection entries have $O(\log(L+1))$ bits, so clearing
denominators in the trace rule preserves the $2^{O(n)}$ times
$\operatorname{poly}(L)$ preparation bound for block length $n$.
One can take any fixed subquadratic power of $N$ for preparation by
choosing the constant number of resets sufficiently large.

With the budget of (1), the sum of the sizes in leaves of all
classical replacements is $o(7^L)$ by (4). To retain the leading
scalar count, replace the last $k=\lceil\log_2(L+1)\rceil$ levels of
each still active branch by ordinary stationary Strassen, with no
further switches. This cannot increase the number of products. It
costs at most a polynomial in $L$ in the derivative estimate by a
crude constant per remaining level. The earlier linear work is
$O(7^L(4/7)^k)$ on the seven-product part by summing block areas.
The replaced classical subtrees have total scalar work $o(7^L)$.
The bottom Strassen blocks therefore give total work
$7\cdot7^L+o(7^L)$, counting each multiplication by a fixed scalar
as an operation. This is separate from the exact per-instance budget
selection below.

## 4. A near-optimal rule for *every* finite product budget

In this section use natural logs. Let $b=\log 2$, $d=\log a$.
For a length-$j$ word $w$ in the ideal seven-letter alphabet
let $X_w$ be the sum of its log costs, one letter of cost $b$ and six
of cost $d$. For real $y$ put

$$
G_h(y)=\sum_{j=0}^h 8^{h-j}\sum_{|w|=j}(X_w-y)_+,
\qquad F_h(y)=7^h+G_h(y)/(7L), \quad L\ge1 .
$$

These are decreasing convex functions of $y$. We prove

$$
G_L(\log D)\le 7L(R-7^L). \tag{5}
$$

At prefix $p$ take slack $y=\log(D/c_p)\ge0$ and remaining depth $h$.
We claim its leaf count is at least $F_h(y)$. This is equality at
$h=0$. At a seven-product node, convexity, (2) and the central lower
bound show that the sum of child bounds is at least
$F_{h-1}(y-b)+6F_{h-1}(y-d)=F_h(y)$. The length-zero hinge is zero
at $y\ge0$. At a classical node,
$F_h(y)\le8 F_{h-1}(y)$, since the newly added length-$h$ sum is at
most $hb7^h$. This already proves (5) for ordinary fallback.

For the general rank-one-output fallback we give the needed slope
bound. Let $A_j=8^{h-j}\#\{w:|w|=j,X_w>y\}$. Away from breakpoints,
$-G_h'=\sum_j A_j$. An active word at depth $j$ contributes at least
$d$ to the hinge at each subsequent step along every extension.
Summing those increments yields

$$
G_h(y)\ge7d\sum_{j=0}^h A_j(1-(7/8)^{h-j}).
$$

Since $A_j(7/8)^{h-j}\le7^h$,
$-G_h'\le G_h/(7d)+(h+1)7^h$. As $7d>1$ and $h+1\le7L$,
$-F_h'\le F_h$. Integrate piecewise to get
$F_h(y-\log c)\ge\min(1,c)F_h(y)$ for every positive $c$.
The fallback bound of Section 1 completes the induction.

**Converse.** Ideal threshold stopping at $T=\exp(y+1)$ incurs
excess at most $G_L(y)$ by charging each stopped prefix in (4) to
its hinge. Also for any integer $k\ge0$ and $y\ge0$,

$$
G_L(y+kb)\le (7/8)^k G_L(y).
$$

Drop the last $k$ letters of each word. They add at most $kb$ and
there are $7^k$ extensions. Shorter words contribute zero.
Take $k=\lceil\log_{8/7}(7L)\rceil$. By (5), given any competitor
at the prescribed budget, a threshold at most $e2^k D$ respects the
same budget. Its error bound is at most a polynomial in $L$ times
the competitor's. No knowledge of the competitor is needed.

Indeed the number of leaves is nonincreasing with the threshold.
Choose the smallest feasible threshold from the distinct values of
$2^j a^{h-j}$ for $0\le j\le h\le L$. Rounding a threshold up to the
next such value leaves all decisions unchanged. If it exceeds the
largest one, use the pure tree. Even the rounded value is at most
twice the proposed one since all powers of two up to $2^L$ occur.
All comparisons use squared rational costs. Dynamic programming in
depth and number of central letters and binary search take polynomial
time in $L$.

## 5. The exponent for a specified number of extra products

Suppose the additive allowance is $2^{\delta L+o(L)}$ with
$0\le\delta\le3$. Put $u=\log_2 a$, $z_*=2^s/8$,
$t_*=u+(1-u)z_*$, and

$$
H(z)=-z\log_2 z-(1-z)\log_2((1-z)/6),\qquad
\delta_*=H(z_*)=3-st_* .
$$

Use the continuous convention at the endpoints. The optimal exponent is

$$
t(\delta)=
\begin{cases}
u+(1-u)z, &0\le\delta\le\delta_*,\quad z\in[z_*,1],\ H(z)=\delta,\\
(3-\delta)/s, &\delta_*\le\delta\le3 .
\end{cases} \tag{6}
$$

To see this, for $0<t<1$ the base-two log of $G_L(tL\log2)$ divided
by $L$ tends to

$$
g(t)=\max_{0\le x,z\le1,\ x f(z)\ge t}
\{3(1-x)+xH(z)\},\qquad f(z)=u+(1-u)z .
$$

Group by length $h\sim xL$ and central fraction $z$. The multiplicity
is $\binom{h}{zh}6^{h-zh}$ with the usual integer rounding. Stirling's
formula gives the exponent, and there are only polynomially many types.
The hinge is at most linear in $L$. Strictly feasible types have a
linear hinge, and approach the maximizing value by continuity for
$t<1$. This proves both estimates. Since $H(z)<3$, take $x=t/f(z)$.
The ratio $(3-H(z))/f(z)$ has its unique minimum $s$ at $z_*$.
Indeed $3-H(z)-s f(z)$ is the binary relative entropy from $z$ to
$z_*$. The ratio is increasing past $z_*$ by differentiating its
numerator after the quotient rule, using $H''<0$ and $f>0$.
Thus $g$ decreases from three to zero, with the two pieces inverse
to (6). Apply (5) and the threshold converse on either side of the
desired exponent. The endpoints follow by limits, $D\ge1$ and the
pure-tree upper bound. In particular $\delta_*\approx2.80685$ is
slightly below $\log_2 7$.

## Reproduction and limits

Run [the exact checker](hybrid.py) from this directory with Python 3.13,
NumPy and assertions enabled.

```sh
python3 -B hybrid.py
```

It brackets the root and exponent by rational series, compares recursive
counts with an independent binomial first-crossing count on 35 budgets,
checks the dyadic kernel and projection identities, and runs an exact
mixed 16 by 16 multiplication. That example uses 2,536 bilinear leaf
products within a budget of 2,657. The count excludes coefficient
multiplications. The proof of (6), the recurrence lower bound and the
classification are not inferred from these finite tests.

The new bound concerns a normwise derivative. It does not address
precision at fixed nonzero unit roundoff, componentwise relative error,
speed on hardware, or the [entrywise unit-box problem](SIGNING.md).
