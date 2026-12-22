# Prime-degree dense-call lower bound for all affine covers and their submasks

Internal, separate from the sharp Ω(Ew) result for a particular
random intercept-periodic cover. For Q=2^m with m prime, every
D-fold graph cover of the affine incidence graph (arbitrary D
and arbitrary physical permutations) and every prescribed
submask of it has the following lower bound in the C908/C935
coordinate-preserving, separately charged dense-call model:
```
  Ω(E * w^(1−ρ)),   ρ=1/[4(1+ε)^2] <1/4,
  ε=1/12838,       1≤w≤Q^(1/4).
```
E is the number of specified output edges. This strengthens the
generic C4-free exponent 3/4 in this prime-degree regime,
including D=1. It is not a rank lower bound outside the model,
a sharpness assertion, or a gap for every composite label degree.

## Balanced incidence input and weighted transfer

Use Timothy Jones, [Explicit incidence bounds over general finite
fields](https://arxiv.org/abs/1009.3899v3), Definition 1 and
Theorem 2. At balanced N≤sqrt Q point and line cardinalities,
the hypotheses hold automatically in the prime-degree binary
field once N is larger than an absolute constant. Its only proper
subfield is F2. For the (strong) antifield condition, choose
λ=γN^(2560/6419)>2; every proper subfield has intersections
of size at most two and is ineligible for the translate clause.
For the whole field, projection size ≤N≤sqrt Q, and there is
just one translate (strictly fewer than the prescribed bound
for large Q). Small N or Q are absorbed into the constant.
Thus the incidence count is O(N^(3/2−ε)) with absolute constants.
For unequal sides M≥N with N≤sqrt Q, sample N elements uniformly
from the larger side (points or lines); the smaller point set
in the applications still satisfies the same automatic hypothesis.
The incidence bound becomes O(M N^(1/2−ε)).

On a lifted physical rectangle of M≥N vertices, project to the
base and let A_i,B_i be sets of base vertices with at least i
tag representatives selected. Because every base edge lifts as
a matching, the total lifted incidence count is at most sum_i
I(A_i,B_i). If N≤sqrt Q all smaller level sides are small
enough for the preceding theorem. Write θ=1/2−ε. Bounding
each summand by C(|A_i||B_i|^θ+|B_i||A_i|^θ), and summing using
sum_i |A_i|=M, sum_i |B_i|=N, gives O(M N^θ), also on submasks.
No independence of tags is required.

## Per-call efficiency optimization

Put h'=min(h,w) for a call's contracted-lane cap. For h'=1
the output flattening suffices. For h'>1 set a=log_(h') M,
b=log_(h') N, a≥b, t=a+b. The primary [Williams fixed-format
rectangular bound](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf)
gives R≥MN(h')^((1−t/4)_+²), as in C935/C934. We also have
R≥M h', N h'. The ordinary C4-free count e≤M+N sqrt M
is valid on every lift because a base backtrack would be a
backtrack in the lift. The two incidence bounds together
therefore limit e h'/R by O(1+(h')^g), where
```
 g≤1−max(a/2,(1/2+ε)b)−(1−t/4)_+².
```
Indeed min(X+Y,Z)≤X+min(Y,Z) absorbs the M term through its
input flattening. At fixed t, the smallest possible max
occurs when a/2=(1/2+ε)b, giving c t with
c=(1/2+ε)/(2+2ε), and this point respects a≥b. Maximizing
1−c t−(1−t/4)_+² over t≥0 yields (1−2c)²=ρ (the quadratic
part attains its maximum at t=4−8c; t≥4 cannot improve).
If N>sqrt Q, use only KST: w≤Q^(1/4) implies b>2 and a>2,
so the KST exponent 1−a/2−(1−t/4)_+² is already negative.
Trivial dimensions or w=1 are harmless.

For each required physical output, projection to its two
endpoint input vectors forces summed contributing lane caps
at least w, exactly as in C935. Summing that projection
inequality and the per-call efficiency shows Ω(E w^(1−ρ)).
The proof combines primary incidence and fixed-format rank
bounds; it claims no new incidence theorem. It is distinct
from the stronger *specific* connected-cover result with
Ω(Ew) and an O(E)-work exact algorithm.
