# A whole-row collision and the exact cost of appending products

This note concerns the [archived 248-term formula](../../fmm/.local/github-fmm/astra-research/branches/neon-square-hunt/7x7x7_m248_ZT.fmm)
for $7\times7$ multiplication. Its input coefficients are $0,\pm1$.
All claims in Sections 1 to 5 use finite BF16 or FP16 inputs. None
requires arbitrary exponents, a linear decoder or a particular order
of the final sums.

**Two different guarantees.** In the original orientation, $2^{91}$
different first rows give bit-identical vectors of 248 products, with
the same subsequent rows and the same signed permutation B. Their true
first output rows are distinct and exactly representable. This rules
out preserving the prefix while reproducing the correct clean first
row. Section 1 gives the inputs.

For a stronger accuracy requirement on both operands, Sections 2 to 5
give an exact repair count. Keep the old 248 products fixed and allow
new products of the same low-precision kind. Count the least number
of new products needed for relative error at most $1/2$ on every
nonzero output with just **one nonzero summand in its true dot product**.
The answer is the same if exact recovery of the whole matrix is required.

| Trace role | Old literal products available | Minimum new products | Total if all 248 are retained |
|---|---:|---:|---:|
| 0 (original), 1, 2, 3 | 1 | 342 | 590 |
| 4, 5 | 6 | 337 | 585 |

The upper bound simply completes the classical set, then ignores
the other old products. If the algorithm can be replaced, the classical
cost is 343, not 585 or 590. These numbers do not apply to promoting
existing sums, exposing operands to the decoder, adding residual
channels of a different kind or exploiting a narrower input distribution.
The [integer-code construction](CAUSAL.md) has a different contract.

## 1. A finite erasure certificate

Use one-based indices in this example. Write the first row of A as
$(x_1,x_2,x_3,-x_4,x_5,x_6,x_7)$, with positive magnitudes. Take the
other six rows to be 512 times

```
-4  3 -3 -2 -4  4 -1
 4 -3  2  2 -4 -2  3
 2 -4 -3  2 -3 -2 -4
 3 -3 -2 -2  4 -1 -1
 3 -1  4 -2  2 -2  3
-1 -3  1  2 -2 -3 -4
```

The rows of B are $e_5,e_3,e_6,e_7,e_2,-e_4,e_1$. The true first
row is $(x_7,x_5,x_2,-x_6,x_1,x_3,-x_4)$. Each magnitude can be
**any normal number** of the chosen format in

* BF16: $[2^{-70},2^{-6})$, giving $64\cdot128=8192$ choices;
* FP16: $[2^{-14},2^{-6})$, giving $8\cdot1024=8192$ choices.

Use signed read-once trees at the chosen precision for the input sums,
rounding each addition to nearest, ties to even, and FP32 scalar
products. One rounding of each exact form instead also works. In
either case the full product vector is identical, including signed
zeros. To see why, split the left forms:

* 161 do not use the first row.
* 77 use both the first row and the suffix. On the displayed unscaled
  suffix each has a nonzero integer sum. Every partial suffix sum has
  absolute value at most 127 before scaling. After scaling, these sums
  are exact in both formats without overflow. At any nonzero such
  multiple of 512 the smaller half-spacing is at least $512\,2^{-p}/2$.
  A small-only subtree has magnitude at most
  $7\cdot2^{-6}(1+2^{-p})^6$, strictly below that threshold.
  At each node with nonzero suffix sum the computed result is exactly
  the scaled suffix sum. At a node with zero suffix sum the result is
  zero or a small-only sum. This follows by induction: cancelling
  two nonzero suffix sums gives zero, and adding a small-only value
  to a nonzero suffix sum loses the small value.
* The remaining 10 read only the first row. All ten corresponding
  right forms vanish on B. In each left form the chosen entry signs
  align all nonzero contributions. Thus the sign of its zero product
  cannot transmit data.

For every fixed decoder observing only these products, at most one
of the $2^{91}$ correct first rows can be returned. Exact recovery
requires at least 91 additional input-dependent bits on this family,
even with B and the suffix known. A decoder returning only an
approximation has a different bit requirement. Values with ratio
$r>1$ force worst relative error at least $(r-1)/(r+1)$ for any
single common answer. The smallest and largest magnitudes of one
FP16 coordinate have ratio $2^7(2-2^{-10})=2047/8$. Thus at least
one of those two inputs incurs relative error at least $2039/2055$.

The file [erasure.py](erasure.py) checks the three support claims,
the arithmetic inequalities and 42 certificates, one per trace role
and choice of first row. The remaining six rows can be in any order,
so these cover $42\cdot6!=30240$ role/order choices, not arbitrary
changes of basis. The roles use cyclic trace rotations and the
transposed swap as in [the earlier note](CAUSAL.md).

In 40 cases B has determinant $\pm1$; in the other two a $6\times6$
minor has determinant $\pm1$ and one input coordinate stays fixed.
Of the 42 cases, 27 use a signed permutation and a single magnitude
range as above. The others use two groups with fixed signs:

| Format | Low magnitudes | High magnitudes | Bits per varying coordinate |
|---|---|---|---:|
| BF16 | $[2^{-17},2^{-13})$ | $[2^{-10},2^{-6})$ | 9 |
| FP16 | $[2^{-14},2^{-12})$ | $[2^{-8},2^{-6})$ | 11 |

In every first-row-only form the largest group present has aligned
signs. Its smallest possible magnitude dominates six smaller entries
even after rounding since $(1-u)^6>(6/8)(1+u)^6$, $u=2^{-p}$.
These families therefore retain the same zero signs. The exact row
products in the two-group cases are representable in FP32: in units
of the smallest spacing their absolute integer coefficients are
below $7\cdot2^{18}<2^{24}$. The certified minor makes these rows
distinct. This gives at least 54 hidden bits in BF16 and 66 in FP16
for **every** tested role and row order. No condition on the decoder
is needed except that it receives no different data on colliding inputs.

## 2. Repair model and the scalar probe

For the remaining sections restrict each input to zero or a representable
number of magnitude in $[2^{-14},768]$. This smaller domain does not
need the suffix of Section 1. A channel is the FP32 product of a signed
left sum and a signed right sum. Each sum has one occurrence per
nonzero coordinate and ternary coefficients. Use either of two models:

1. Round each exact sum once to the chosen format.
2. Use a fixed binary addition/subtraction tree per sum, rounding at
   every join in the chosen format. Shared partial sums are fine if
   every unrolled sum is read-once.

All operations round to nearest, ties to even. The decoder is an
arbitrary fixed function of the vector of product bits, including
signs of zeros. It receives neither raw operands nor additional data.
It need not be efficient. Arithmetic in the decoder may be exact.
There is no input-dependent selection of channels or trees.

Fix an A coordinate $x=(i,l)$. Vary only this coordinate between
$t=2^{-14}$ and $4t$. We will choose the remaining 48 entries to
hide this variation from mixed left forms, leaving only forms equal
to $\pm A_{il}$. Call these singletons at $x$. If their right forms
vanish on B, the two product vectors are identical, even in the sign
bits of zeros. When $B_{lj}\ne0$ and $B_{hj}=0$ for all $h\ne l$,
the true output at $(i,j)$ is $tB_{lj}$ or $4tB_{lj}$. The intervals
of relative error at most $1/2$ are disjoint. The same test applies
with the two inputs swapped and transposed.

### One rounding per form

For any competing repair with at most 342 appended products there
are at most 590 total channels. Choose each other A entry independently
from the 640 values

$$
 \pm 2\{1,\ldots,256,258,260,\ldots,384\}.
$$

All are representable. Each mixed form containing $x$ has probability
at most $1/640$ of a zero background, by fixing all but one other
coefficient. The union bound gives a choice avoiding every such zero.
At a nonzero even integer the two small same-sided perturbations give
the same rounded value, including if the integer is itself a midpoint.
The smallest positive distance from such an integer to a distinct
nearby midpoint in either format is at least $2^{-11}$. All sums are
below $48\cdot768+1$ in absolute value. Only singleton channels at
$x$ can transmit the choice.

### Read-once trees

Use twice an odd integer at every other coordinate, with sum of their
unscaled absolute values at most 256. All partial background sums are
exact in both formats. Along the path from $x$ to the root, the first
nonzero sibling sum erases the perturbation, since its magnitude is
at least 2. If a mixed channel can transmit the perturbation, **every**
sibling subtree on this path must have an even number of leaves:
an odd number of odd integers cannot sum to zero.

A given tree has at most one candidate leaf with this property.
Every subtree on a candidate path has odd size. At a fork the path
must follow the odd child and the sibling must be even. This gives
a unique candidate or none, independent of the chosen odd integers.

For any designated set of $M\le208$ mixed candidates at the same
coordinate, one may silence all of them at once. For each choose
one nonempty sibling form and require its signed sum to be nonzero.
Assign the 48 other coordinates in any order. If $q$ constraints end
at the current variable, at most $q$ values are forbidden. There are
at least $q+1$ nonzero odd choices of absolute value at most $q+1$.
The total absolute budget is at most $48+M\le256$. Thus one can
kill these candidates without creating a candidate at another leaf
of the same tree.

## 3. Why all mixed additions can be excluded in the lower bound

First use only six arbitrarily selected output columns at each
coordinate $x$. Take B supported in row $l$ in those columns.
If fewer than six potentially transmitting channels remain, a
nonzero vector of six entries of B simultaneously kills their right
forms. Indeed, for a rank $s<6$ ternary matrix, choose $s$ independent
rows and $s$ independent columns plus one further column. The signed
maximal minors on these $s+1$ columns give a nonzero null vector.
Each entry is bounded by $s^{s/2}$ by Hadamard, with the empty minor
equal to one. Its total absolute mass is at most $5^{5/2}\cdot6$
by this crude bound. The sharper bound is $(s+1)^{(s+1)/2}\le216$:
append the signs of the minors, adjusted for cofactor signs, and expand
the determinant. All inputs and all right partial sums are exact.
This would give the impossible collision of Section 2. Hence at least
six transmitting slots are needed at each $x$.

For the original channels at most 51 forms on either side contain any
given coordinate, and at most 29 singletons occur on either complete
side. The verifier checks both facts. In the tree model, at each
coordinate silence all old mixed candidates and up to 150 additional
mixed candidates. This uses at most $51+150\le208$ constraints.
Potentially transmitting slots at different coordinates are disjoint
by the unique-candidate property, even though their probes differ.
If any coordinate had at least 150 new mixed candidates, the total
remaining would be at most $29+342-150=221<6\cdot49$, impossible.
Thus all old and new mixed candidates can be silenced at every
coordinate. This reasoning applies separately on both sides.

We may now count only channels singleton on the side being tested.
The one-round model already has that property by Section 2.

## 4. A disjoint packing of tests

A literal channel is $\pm A_{il} B_{lj}$ with both inputs singletons.
There are 343 classical triples. First mark all triples already present
as literals. For each unmarked triple give responsibility to either
the A coordinate $(i,l)$ or the B coordinate $(l,j)$. The latter
uses the transposed problem. We describe an A group; B groups follow
by transposition.

At $x=(i,l)$ let $J$ be its assigned columns. For each $j\in J$
the certificate supplies a right test matrix

$$
 P_j=E_{lj}\quad\text{or}\quad
 P_j=E_{lj}\pm E_{hg},\quad h\ne l,\quad g\notin J .
$$

It verifies all of the following:

1. Every old channel singleton at $x$ has right pairing zero with
   every $P_j$ in this group.
2. The supports within a group are disjoint. There are at most six
   tests per group, at most four if any uses a second entry.
3. Over all groups, including the transposed groups, the ordered
   pairs of physical input coordinates $(x,y)$ with $y$ in any test
   support are disjoint, always written in A,B order.

The second entry can cancel a contribution to an old right form.
It never changes the dot product in an assigned column. The file
[packing.py](packing.py) constructs and then independently checks
these assignments by integer arithmetic. Its search need not be
optimal or exhaustive. The returned assignments cover every missing
triple exactly once.

Count new channels singleton at $x$ whose opposite form has any
nonzero pairing on these tests. There must be at least $|J|$.
Otherwise take a nonzero vector $c$ in the nullspace of the new
pairing rows and set $B=\sum_{j\in J}c_j P_j$. All old singleton
pairings already vanish. For a group without second entries the
six-column argument in Section 3 applies. In a group with second
entries the pairing coefficients have magnitude at most 2, and the
rank is at most three. The same cofactor construction gives
$|c_j|\le (2\sqrt3)^3<42$. Each $c_j$ occurs at most twice, hence
the total absolute mass of B is below $8\cdot42=336$. Every form
whose exact sum is zero has positive and negative mass each below
168. Every partial sum in such a form is therefore exact even in
BF16. Nothing requires the nonvanishing right forms to be exact.
The two tested product vectors coincide, but a column with $c_j\ne0$
requires different answers. This proves the count.

One new channel can count in at most one group. A channel singleton
on one side alone has only that side's group. For one singleton on
each side, condition 3 prevents double counting, even for a pair
with mismatched inner indices. Summing the group sizes proves the
lower bounds 342 or 337. This step needs no enumeration of possible
new formulas and no assumption that the decoder is linear.

## 5. Attainment and checks

Append the missing literal channels. FP32 stores each product of two
allowed inputs exactly: the significand requires at most 22 bits
and the range is safe. A decoder with exact dyadic addition returns
the mathematical product, or rounds it once for output. All old
literal signs are known. The other old channels can be ignored.
The argument counts product channels, not memory traffic or latency.

Run in this directory with assertions enabled:

```sh
../../hubble/.venv/bin/python -B erasure.py
../../hubble/.venv/bin/python -B packing.py
../../hubble/.venv/bin/python -B repair.py
python3 -B erasure_metal.py --device cpu
python3 -B erasure_metal.py
```

The first three scripts require NumPy. The last two also require
PyTorch; the default device is MPS. The input archive is checked by
digest in [prefix_witness.py](prefix_witness.py). On the M4 with
PyTorch 2.14.0, for each format and backend, 42 cases with 256
distinct first outputs each produced 2,666,496 FP32 product words,
of which 1,495,552 were zeros. No product bit changed within a case.
The hardware check uses a balanced tree. The argument for all trees
is the induction in Section 1, not extrapolation from the sample.

## 6. Separate result: the minimum for a fresh seven-by-seven design

For either model of Section 2 any design meeting even the one-summand
accuracy condition needs 343 channels. At equality it contains every
classical product up to sign and reordering. The following optional
finite lemma is used here, **not** in the append-only theorem.

Every rank-deficient ternary matrix with seven columns has a nonzero
integer null vector of maximum entry at most 216 and total absolute
mass at most 512. Rank at most five was treated above. For rank six
use the seven signed maximal minors of six independent rows and
divide by their gcd. Hadamard gives the entry bound. The sum of the
squared minors equals the determinant of the row Gram matrix by
Cauchy-Binet. If the gcd is at least two the mass is at most
$\sqrt{7\cdot7^6}/2<512$. Otherwise the rows are independent modulo
two, so their support patterns are distinct.

Only profiles with seven times the product of row support sizes
greater than $512^2$ need checking. At most one row has size seven.
If none does, six rows of size six are possible. With one size five
and five size six, use two disjoint pairs of size-six rows. Their
inner products are odd since their omitted columns differ. The Gram
determinant is at most $5\cdot6\cdot35^2$ by the block determinant
inequality, already sufficient. With one full row, only five size-six
rows or four size-six rows plus a size-five row remain. Two size-five
rows and three size-six rows give at most $7\cdot25\cdot6\cdot35$
by the same pair argument. All smaller profiles are excluded directly
by the product bound.

Permute the distinct single holes to the first available columns.
A double hole, if present, overlaps their set in zero, one or two
places. Normalize the first row by column signs and the first
nonzero entry of each subsequent row by a row sign. This leaves
five finite cases. [repair.py](repair.py) enumerates the remaining
signs, pruning when the current Gram determinant times the unprocessed
row sizes cannot exceed $512^2/7$. This is valid by orthogonal
projection. Exact integer elimination leaves 0, 492, 0, 0 and 24
matrices, respectively. On the survivors the maximum primitive
mass is 90. This completes the finite lemma.

For a right form annihilating this vector every partial sum has
magnitude at most 256. Thus Section 3 now forces seven transmitting
channels per coordinate. For read-once trees the potential channels
are disjoint across coordinates, and any one mixed candidate can be
silenced at its unique coordinate. At equality none can be mixed.
For one-round forms the union bound already silences all mixed terms.
Apply the argument on both sides. With only singleton pairs left,
a missing literal makes its corresponding matrix-unit product
undetectable by the positive two-amplitude test. Thus all 343 must
occur. This proof does not cover additions with repeated leaves,
hidden precision changes, or an adaptive choice of tree.
