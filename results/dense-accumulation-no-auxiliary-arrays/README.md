# Exact dense matrix accumulation without auxiliary arrays

Compute \(C\leftarrow C+AB\) for dense nonaliasing arrays. The initial
entries of \(C\) are arbitrary, not zeros. Pick any largest of the three
arrays and permit it to hold temporary values. When this array is an
input, the algorithm restores it and never writes to the other input.
When it is \(C\), neither input is ever written. No other writable
array is needed. The fixed schedule uses a constant number of scalar
registers in addition to the three arrays and the cache copies of
their own addresses.

The same schedule attains the full ordinary joint work and traffic
exponent region at any fixed number of physical cache interfaces.
Every original array can have its own prescribed row-major or
column-major layout. There is no tall-cache assumption beyond room
for a constant number of lines. The statement concerns
formal exact scalar arithmetic, not rounding, bit packing, measured
speed, or an output tape that can only receive final values. The standard
Strassen specialization is an unconditional fixed-base result:
Section 6 proves subcubic both-inputs-read-only accumulation using
no auxiliary arrays even without the new exponent theorems.

## 1. Statement and dependencies

Let \(X=(a,b,c)\) be the exponents of the row, contraction and column
dimensions; let \(v(X)=(b+c,a+c,a+b)\), and let \(G=\max v(X)\).
Write \(N^{\mu_j}\) for the cache capacities, in nonincreasing order
from slow to fast, and \(N^{\beta_j}\) for the aligned line sizes,
also nonincreasing toward the processor, with \(0\le\beta_j\le\mu_j\le G\).
The capacities have sufficiently large constant factors when cache and
line exponents coincide. Lines need not divide one another. We allow
explicit transfers, inclusive or separate physical stores, and one
common address space. The slow arrays start and end in the main store.
Let \(\eta_j\) be the line-count exponents and \(\tau\) the work
exponent. At exponent resolution the exact region is
\[
\begin{gathered}
 X=\sum_{i=0}^s X_i,\quad X_i\ge0,\quad \eta_j+\beta_j\ge G,\\
 \max v\!\left(\sum_{i\ge j} X_i\right)\le\mu_j,\qquad
 \sum_{i<j}\omega(X_i)\le\eta_j+\beta_j-\mu_j,\qquad
 \sum_{i=0}^s\omega(X_i)\le\tau .
\end{gathered}                                                    \tag{1}
\]
Here \(\omega\) is the ordinary rectangular arithmetic exponent in
the exact ordinary formal model. It is not the exponent of the dirty
compiler's finite base; the proof absorbs the finite-base factor
using arbitrarily large exact seeds. All statements allow arbitrary
positive exponent slack.

The dirty implementation below is unconditional for any provided
family of exact split seeds; it uses only their coefficients and
ordered products. It applies over every associative unital ring
when those coefficients are integers. The numerical all-ring upper
in (1) uses the late-2026 exact integer-seed constructions, including
the universal constructions in the
[December thin multiplication source](https://github.com/izulin/thinmatmul/blob/f0ff8b1c08585df3914ebe0dfd036a4f5131fe49/main.tex).
The sharp field lower uses the independently reviewed
finite-hierarchy mixed-jet theorem. In turn, that lower relies on the
[unrefereed homogeneous contact-tripod theorem and rectangular exponent](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf)
and [unrefereed convex spectral-price results](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026).
No lower for general rings or bit algorithms is asserted.
See [the lower proof](LOWER.md) for the phase-cover bound and its
spectral dependencies. For example, the square one-cache optimum
is work \(N^{9/4+o(1)}\) and line traffic
\(N^{9/4-\mu/8-\beta+o(1)}\), with no separate writable array and
both inputs immutable. This example uses the cited exponent
results. It is not a measured runtime claim.

## 2. A product into dirty memory

For one rank label of a fixed split seed, let \(A'\) and \(B'\) be its
two linear operand combinations, and \(J\) its linear output decoder.
Take three disjoint dirty child arrays \(U,V,Z\), a target \(T\), and a
disjoint reusable suffix for child scratch. Subtract \(J(Z)\) from \(T\).
Perform four signed child accumulations into \(Z\), restoring \(U,V\)
after use. The products in order, written with respect to the old
\(U,V\), are
\[
 UV,\quad -(U+A')V,\quad (U+A')(V+B'),\quad -U(V+B').
\]
Each toggle adds or subtracts the needed linear combination directly
into the corresponding dirty array. The four products sum to \(A'B'\)
by ordered distributivity, in every characteristic. Add \(J(Z)\) to
\(T\), then repeat the four calls with their signs reversed and restore
\(U,V\) again. The net update is \(T\gets T+J(A'B')\). All dirty
addresses, including \(Z\) and its descendants' scratch, return to
their old values. The proof does not divide by coefficients, assume
the dirty words are independent, or read outside their typed shapes.

At a node the compiler keeps only the three current-label banks and
the recursive suffix. Borrowed space is a constant multiple of the
largest physical mode of the call. For a fixed-dimensional hierarchy,
any positive-size exponent decreases geometrically with depth along
its fixed-base recursive segment. A mode that stays constant costs at
most logarithmically many words over such a branch; if all modes at a
segment are constant the segment is a leaf. The geometric bound holds
asymptotically for each nonconstant fixed shape. Linear combinations,
decoder scans, and all restorations use \(O(1)\) streams through typed
blocks. Each base rank \(r\) becomes at most \(8r\) recursive calls.
A sufficiently large fixed seed makes \(\log_d8\) arbitrarily small
for its scale base \(d\). Linear work per node is no larger in exponent
than the recursive work since each base mode size is at most the rank. No assertion about
numerical stability or finite crossover
follows from this construction.

## 3. Borrow addresses from one original array

Partition each of the three physical axes into a sufficiently large
fixed number of intervals on every positive-exponent axis. Any
axis of constant length may be left intact. Order the loops over
the ordinary triples of intervals; each call adds exactly one
contracted slice into its output subrectangle. Each operand and
target call is therefore a view of one fixed tile of its original
array. No original bank is repacked. The temporary typed banks have the
packed layout of Sections 4 and 5.

Choose the largest original bank as the lender. If \(G>0\), it has
a positive-exponent axis. If its leading, slower-varying physical
axis has positive exponent, bisect that axis and keep the two bands
in their given memory order. If the slow axis has constant length,
bisect the faster axis and use the half of any one physical row or
column, as appropriate, as the loan. Either available loan has
length \(\Theta(N^G)\). Refine the tile axis partition so that the
lender view never crosses the split. Borrow a contiguous range in
the opposite half.
Its logical addresses do not overlap the lender tile of that call.
The other two arrays are disjoint by hypothesis. All recursive dirty
arenas are consecutive subranges of the borrowed addresses. Restoring
the entire range means a later call may use either band, regardless of
which earlier calls changed entries of \(C\). In particular a pending
zero or uncomputed output is not required.

More quantitatively, first fix all recursion templates and hierarchy
tile constants. Each root tile is a constant factor smaller in each
positive-exponent physical axis, so all of its three modes have size
at most \(o_{\ell\to\infty}(1)N^G\) when the fixed partition count
\(\ell\) increases. If a positive mode exponent equals \(G\), at least
one of its two axes was partitioned. Modes of smaller exponent give
\(o_{N\to\infty}(1)N^G\) regardless. Section 2's bound on the buffer
sizes can therefore fit in a band of area \(\Theta(N^G)\), and the
number of independent root calls is a constant for exact fixed
rational tile shapes. To realize arbitrary exponent splits, approximate
each \(X_i\) componentwise from below by rational seed shapes, with
arbitrarily small total error. Cover the original axes with at most
\(N^{O(\epsilon)}\) additional root tiles if the approximation error
is \(\epsilon\). This only spends admissible exponent slack and never
pads a bank to a larger physical exponent. Rounded edge tiles
use virtual zeros at absent input coordinates; decoded values of
absent target coordinates are discarded. Scratch occupies true
lender addresses even for a padded computation. For \(G=0\) use the
literal constant-size multiply-add. The proof assumes no uncharged
external slots or writable padding.

This is why the construction applies to all aspect ratios. When a
largest bank is \(A\) or \(B\), borrowing that bank may be necessary
for this argument. It does not show both inputs can stay immutable
in such a shape. When \(C\) is largest, only \(C\) is ever writable.
If the caller wants a multiplication rather than an accumulation,
it may first initialize \(C\) to zero. This statement does not
replace a true write-once output with an accumulation.

## 4. One execution at every physical cache interface

Use the split in (1). For step \(i\) use a fixed exact split recursion
for outer format \(X_i\) on typed blocks for the suffix. This multiplies
a left block by a right block in the given order; integer coefficients
are central. Apply the dirty compiler of Section 2 to each of these
steps. Use packed layout within the borrowed wrapper and its temporary
child views, with each suffix block a contiguous range. Every call executing
the suffix \(\sum_{h\ge j}X_h\) uses only a constant number of
\(\Theta(N^{\mu_j})\)-sized typed banks across its entire recursive
subtree. Because the suffix exponent fits \(\mu_j\), choosing the
blocking constants small enough fits the subtree's full resident
words in store \(j\). Inputs, target and restored scratch may all
be loaded and written back. Every descendant then stays below the
slow side of interface \(j\). The cost is \(O(1+N^{\mu_j-\beta_j})\)
line transfers per entered suffix call. The extra dirty reads and
restoration writes only change the constant. With an exponent-zero
capacity the same statement is read at the scale of a sufficiently
large number of scalar and line registers.

Ancestors of these calls still execute their own addition and
restoration scans, with no free arithmetic outside the fastest
store. For an ancestor at step \(i<j\), a scan of a local typed block
of length \(L\) costs \(O(1+L/N^{\beta_j})\) lines at interface \(j\).
There are a fixed number of simultaneous streams. A nondivisible
nested line can add at most \(O_s(N^{\beta_j})\) words to the
interval affected by a lower interface: all lines closer to the
processor are at most a constant times as long. A boundary write
loads the existing enclosing line and changes just addressed words.
This works even if a line contains words belonging to both the
active tile and the borrowed band. No two writable scalar addresses
alias; coherence can use a single managed copy of each live
boundary line and charge the read-modify-write as one more transfer.

Traffic charges the full recursive scan volume within a step. Let a
fixed seed of step \(i\) have rank \(r\), and let \(d_{\max}\le r\)
be its largest mode size. Suppose that a step-\(i\) subtree has
\(\ell\) levels of the fixed seed. At depth \(t\), it has at most
\((8r)^t\) nodes, each scanning a constant number of typed ranges
of length at most \(d_{\max}^{\ell-t}\) times its suffix block size.
Summing the scans and their constant boundary fees costs at most
\(O((8r)^\ell)\) times one suffix block's volume plus its boundary
fee. This allows scans near the step's root to be larger than an
individual suffix block. Multiplying by the preceding steps' node
counts, the line count for scans at step \(i\) is bounded in exponent
by the following estimate, using the *complete step-\(i\) recursion
tree* (not just one call per suffix):
\[
 \sum_{h\le i}\omega(X_h)+\max v\!\left(\sum_{h>i}X_h\right)-\beta_j
 \ \le\ \sum_{h<j}\omega(X_h)+\mu_j-\beta_j .                 \tag{2}
\]
Indeed \(v\) is linear, the suffix \(j\) fits its box, and
\(\max v(X_h)\le\omega(X_h)\) for every \(i<h<j\).
The term \(+1\) is also covered because \(\mu_j\ge\beta_j\) and
\(\sum_{h\le i}\omega(X_h)\le\sum_{h<j}\omega(X_h)\).
Each ancestor visited at most the ordinary near-optimal node count
up to arbitrary exponent slack, including the factor eight.
Thus the total line exponent at \(j\) meets (1). Work multiplies
the per-step counts and has exponent at most \(\sum_i\omega(X_i)\).
The proof uses the same chronological tape and actual nested
transfers at all interfaces, not an unrelated transfer plan for
each budget.

For necessity over fields, collapse the stores from interface \(j\)
inward into one cache of \(O(N^{\mu_j})\) words. Expand each crossing
line into its scalar transfers. These plans share the same exact tape
at every interface. The mixed jet in \(A,B\), keeping the old \(C\)
fixed, is \(AB\). Modifying and then restoring a raw input creates
normal internal versions of that address; it does not add ports to
the lower theorem. Its finite-hierarchy bound gives (1). There is
also a compulsory traffic floor at each interface, since the formal
product uses every coordinate of both inputs and every output
coordinate is updated. This lower does not assume the dirty
implementation.

## 5. Packing fixed external arrays without a clean copy

In each external root tile use Section 2's signed wrapper once with
one rank label and identity decoder. Its \(U,V,Z\) are the full
ordinary dimensions of this tile and live in disjoint contiguous
parts of the true lender range. Each of the eight child calls uses
the hierarchy algorithm of Section 4, with all internal views in
packed order. For a toggle \(U\mathrel{\pm}=A_{\rm raw}\), temporarily
convert the physical contents of \(U\) from its packed order to
the padded ordinary row or column order used by the original input.
Scan the valid coordinates of the external view and of \(U\) in
the same physical order, do the signed update, then restore the
packed order of \(U\). Do the analogous operation for \(V\).
Convert \(Z\) temporarily when its value is subtracted from or added
to the raw target. This changes neither the signs nor the algebraic
proof of restoration. It does not duplicate or move an original
input. Positions missing from a padded input or target are skipped
in the scans. They are valid dirty words only in the temporary
typed arrays.

Each padded temporary bank has physical dimensions that are products
of its fixed seed radices. A coordinate consists of \(O(\log N)\)
mixed-radix digits. Ordinary row or column order lists the digits of
one axis and then the other; the packed order lists the same digits
in the order of the recursion. All padded addresses represent all
digit tuples. The desired conversion is a permutation of the
digits, implemented by \(O(\log^2 N)\) adjacent digit swaps, with no
auxiliary array. An adjacent swap of radices \(a,b\) acts separately
on every prefix interval of length \(ab\,u\), where \(u\) is the
product of the remaining suffix radices. It sends its code
\(b i+j\) to \(a j+i\), leaving the suffix coordinate unchanged.
Decompose this fixed \(ab\)-element permutation into transpositions
in advance. Each transposition exchanges two runs of length \(u\)
element by element, with constant scalar registers. Visit the prefix
intervals in increasing order.

At interface \(j\), if a prefix interval has at least one line's
length, its constant number of run swaps costs
\(O(1+u/N^{\beta_j})\) lines, with a constant depending on \(a,b\).
The \(+1\) is subsumed by the interval length divided by line length.
If an interval is shorter than one line, keep the line or two
boundary lines that cover it and reuse them over consecutive
intervals. Any deeper boundary spill is confined to a constant
number of adjoining lines at interface \(j\). In the long-run case
there are just two monotone streams, and a deeper spill costs the
same constant boundary overhead. This implements the same swap
trace at all interfaces, with \(O(1+F/N^{\beta_j})\) line transfers
per adjacent swap on a buffer of \(F\) words. Its arithmetic and
address work are \(O(F)\). A cache need only hold a fixed number of
lines, not a square of the line length. No digit ordering is
assumed about the external unpadded dimensions; the swaps are used
only inside the padded loan range.

The signed raw scans between conversions have the same form of
bound at every level. Process both arrays in the given major order.
A contiguous padded buffer is scanned or a subsequence of it is
visited monotonically. An external tile can be scanned within its
ordinary row-major or column-major envelope in \(O(1+N^G/N^{\beta_j})\)
lines, even if a small part of each row is used; the enclosing
original array itself has only \(O(N^G)\) words. Monotone valid-only
access can skip unused addresses. Fixed stride padding of a constant
factor changes this estimate only by constants. The overall
conversion cost is consequently within the compulsory traffic floor
at exponent resolution. Its work is \(O(N^G\log^2 N)\) per external
root tile and is covered by the work floor after the admitted
approximation slack. Those copies are changes to original lender
words in place. There is no clean padded array, no auxiliary slow
address, no free transposition, and no numerical stability claim.

## 6. Recurse at the original seed rank

The outer wrapper in Section 5 still borrows \(U,V,Z\)
and invokes eight signed calls to restore them. Those three arrays
are now genuine mutable inputs and output, so each of the eight
calls can use the existing Dumas–Grenet unit-pivot accumulation
technique. This removes the factor eight from *every interior level*.

For completeness, in a rank term with coefficients \(\alpha,\beta,w\)
choose unit pivots \(\alpha_p,\beta_q,w_t\). All coefficients act
centrally. Prepare the \(p\)th left block by scaling it by \(\alpha_p\)
and adding the other left blocks with their coefficients. Prepare
the \(q\)th right block in the same way. On the result bank replace
each other result block \(C_j\) with
\(C_j-(w_j/w_t)C_t\), then scale \(C_t\) by \(w_t^{-1}\).
One recursive multiply-add to \(C_t\) now uses the two prepared
blocks, with no new array. Scale \(C_t\) back by \(w_t\),
undo the other-result preconditioners using the *new* \(C_t\),
and undo the preparation of the two operand blocks. This gives
\(C_j\leftarrow C_j+w_j A'B'\) and exactly restores both operands.
Rank terms with a zero coefficient vector can be omitted. Top-level
negative calls can negate one temporary operand before the call
and restore it after. There is no stack of saved scalar data or
scale factors. This interior is prior; the new part is using it
behind the read-only dirty wrapper and counting its physical
layouts and traffic.

Consequently any fixed exact ordinary seed with these unit pivots
has the usual rank-\(r\) recursion tree, not the rank-\(8r\) tree.
The allocating wrapper is outside that entire tree, once per
external tile. The same packed line-residency proof works with
\(r\) in place of \(8r\). The direct level sum of scan sizes is
geometric when rank strictly exceeds the largest mode, as for
Strassen. More generally the equality case only adds logarithmic
overhead, which does not change the stated exponent regions.

For integer coefficients there is also a version without a unit
pivot hypothesis. Given a nonzero integer row \(\alpha\), write it
as \(g_\alpha\alpha_0\) with \(\alpha_0\) primitive. Extend
\(\alpha_0\) to a unimodular matrix and use its elementary
coordinate operations on the mutable left bank. Its first block is
now \(\alpha_0 A\). Do the same for the right bank. On the result
bank take a unimodular change of basis sending \(w\) to
\(g_w e_1\), where \(g_w\) is the positive coordinate gcd.
These maps and their inverses use only swaps, sign changes and
integer additions of one block to another. The child call adds
the product of the prepared blocks scaled by
\(g_\alpha g_\beta g_w\) into the first result block.
Undo all three basis changes. The incoming scale multiplies the
child scale; the full scale is a fixed constant for each leaf of
the tape and can be evaluated there. No division in the coefficient
ring is needed. If every scalar action must be implemented by
additions, the product of fixed-base integer scales has
\(O(\log N)\) bits and costs at most polylogarithmic overhead.
For unit pivots the preceding scaled-block version needs no such
overhead.

For example, the standard \(2\times2\) Strassen seed works over any
associative unital ring, since all its pivots are \(1\) or \(-1\).
On square matrices the resulting read-only-input \(C\leftarrow C+AB\)
algorithm uses \(O(N^{\log_2 7})\) arithmetic work and only the
original \(C\) addresses as dirty space. It incurs at interface \(j\)
at most
\[
 O\!\left(
   (1+N^2/L_j)(1+\log^2 N)
     +\frac{N^{\log_2 7}}
       {L_j M_j^{\,\log_2(7)/2-1}}
 \right)
\]
line transfers, where \(M_j,L_j\) are the capacity and line width
in words. This is the usual count obtained by cutting the packed
square recursion when its side is \(\Theta(\sqrt{M_j})\), plus
the charged row/column layout conversion. The cache fits at least
a fixed number of lines, with \(O(1)\) total extra scalar words
on the fixed tape. This explicit Strassen upper, unlike the
numeric optimum in (1), uses no result from the 2026 exponent
preprints. It gives no measured speed or floating-point accuracy.

## Comparisons and replay

[Dumas and Grenet, JSC 2026](https://doi.org/10.1016/j.jsc.2025.102523)
allow mutable inputs and restore them after fast accumulation. Their
[author manuscript](https://www-verimag.imag.fr/~grenetb/publis/DuGre26.pdf)
puts the read-only dense accumulation contract in cubic Algorithm 3.
[Boyer, Dumas, Pernet and Zhou](https://arxiv.org/html/0707.2347v5)
already borrow virgin output in fully in-place read-only overwrite
(Section 7.1); their accumulation with immutable inputs uses a
quadratic-size temporary chunk (Section 7.2). Their overwrite
geometry and the signed dirty-product idea are prior.
[Morrison Orozco, Sheffield and Williams, 2026](https://arxiv.org/html/2610.24377v1)
give low-clean-space catalytic multiplication using
\(N^{\omega+o(1)}\) dirty space, with a different output contract.
Their Lemma 5.1 already explains two passes with dirty output.
The [Frigo, Leiserson, Prokop and Ramachandran cache-oblivious paper](https://www.cse.wustl.edu/~angelee/archive/cse341/fall14/papers/FrigoLePr%2B99.pdf)
gives standard tall-cache transposition and square multiplication
bounds. The layout argument here only permutes fixed-radix digits
inside a dirty padded bank and permits polylogarithmic overhead.
The new claim concerns the identity of temporarily writable original
arrays and the full physical work/traffic profile on ordinary layouts,
not the invention of catalytic computation or a new ordinary
arithmetic exponent.

Run `bash replay.sh` for word-exact controls: ordered noncommuting
integer-block multiplication with all three lender choices, padded
edge tiles, both major orders with actual dirty digit permutation,
independent dirty contents, all inputs and borrowed slices restored, nondividing physical
transfer intervals, the original-rank unit-pivot interior, and
integer gcd basis maps.
The replay does not measure speed or replace the asymptotic proof.
