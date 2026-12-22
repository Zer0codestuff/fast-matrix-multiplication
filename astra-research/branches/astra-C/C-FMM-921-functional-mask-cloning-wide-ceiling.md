# C921 · Functional mask cloning imposes the affine intrinsic ceiling 2/3

Let $T_{Q,w}$ be affine-incidence selected output multiplication. Its
ordinary, border, and asymptotic rank over every data coefficient field
are at least the asymptotic rank of the **dense rectangular tensor**
$\langle Q,w,Q^2\rangle$. By
[Vassilevska Williams, tight rectangular exponents, Theorem 1](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf),
if $\alpha=\log_Q w\in(2/3,1]$ this yields
$$
     \widetilde R(T_{Q,w})
       \ge Q^{(2+3\alpha)^2/(8\alpha)}
       =Q^{\,3+(3\alpha-2)^2/(8\alpha)}.
$$
Consequently leading $Q^3$ is impossible for every fixed width
exponent strictly above **2/3** (for $\alpha>1$ just restrict the
lanes). The conclusion uses the tight rectangular lower bound, not
an old folklore claim about the dual exponent, and applies to
arbitrary exact or border decompositions, not only signed gates.
It is an upper ceiling on the leading-one range, not a proof of
attainability at 2/3. It improves the threshold in C916 and C918 **for this affine
mask**, using a different reduction; it need not dominate their
pointwise rank exponents. For example, at $w=Q$ C918 gives exponent
$19/6>25/8$ from this note, so the two lower bounds can be used together.

## Exact one-copy linear restriction

Before the mask operator, set every width-w row on line $(a,b)$ to
the same input vector $X_{a,*}$, independent of the intercept b.
Keep the other input vectors $Y_{(x,y),*}$ fully independent.
For each a and each point $(x,y)$ there is precisely one incidence
with that slope and point, namely $b=y-ax$. The requested output
at that position is exactly
$$
    \sum_{\ell=1}^w X_{a,\ell}Y_{(x,y),\ell}.
$$
There are $Q^3$ such pairs $(a,(x,y))$ and the original $Q^3$ output
coordinates are in bijection with them. Thus the restriction is
just one linear cloning map on the first input leg and one output
reindexing; no off-mask outputs, tensor rotations, border
degenerations, lookup interpolation, or polynomial-cost group
arithmetic on the data is used. It holds identically over every
data field and over any data ring as a statement of ordered products.

The dense shape logs are $(2,1,\alpha)$ up to permutation.
Theorem 1's curved branch starts at $2/3$, exactly as above.
The asymptotic rank of a fixed rectangular tensor with these logs
is bounded below by the corresponding exponent: tensor powers have
the fixed ratio geometrical grid of all dimensions. If their
asymptotic rank exponent were smaller, recursive application of a
large fixed-power algorithm and padding to the next grid size
would contradict the quoted arithmetic-exponent lower bound
(as in C916). Over the algebraic closure asymptotic rank is no
larger than border rank and scalar extension cannot raise
ordinary or asymptotic rank. Therefore this lower is independent
of both data and label characteristic.

## Broader functional mask and comparison with C920

Let row labels be $(a,b)$ with $a\in A,b\in B$, point labels
$(x,y)$ with $x\in X,y\in B$, and mask $y=b+\Phi(a,x)$ for
**any** function $\Phi:A\times X\to B$ into an additive finite group.
Cloning rows over b gives $\langle |A|,w,|X|\,|B|\rangle$.
Cloning columns over y instead gives
$\langle |A|\,|B|,w,|X|\rangle$. Both are simultaneously valid
lower restrictions of the same selected-output tensor. For
$|A|=|X|=Q^d,|B|=Q^b$, the corresponding width ceiling from
dense clipping is $d(d+b)/(2d+b)$, at output count $Q^{2d+b}$.
This does not subsume the C920 resolvable-mask ceiling
$d\,\alpha_*$: for example with $b\ge3d$ the latter is stronger.
The two restrictions therefore give complementary barriers even
within the functional-mask class, and C920 covers general
resolvable masks without this particular functional presentation.

This also applies to any graph mask whose rows partition into
classes that partition all columns by the rows' neighborhoods:
cloning each class's row input gives a dense output between the
classes and the column vertices. It is not a statement that
arbitrary selected-output algorithms are impossible above 2/3;
the displayed exponent is in the affine label scale Q and this
proof uses this graph's exact regular functional cover.
