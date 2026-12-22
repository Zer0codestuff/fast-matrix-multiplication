# Packed optimal Word RAM evaluation for the connected all-density masked circuits

**Internal candidate; packed layout is part of the statement.**
For the connected arbitrary-sheet separator and the uniform
small-width construction in
RR-SUNIT-UNIFORM-BOUNDED-INTEGER-WORD-RAM-SEPARATION.md,
assume \(s\ge c m\) for any fixed \(c>0\). Over any
presented data field \(\mathbb F_{q_d}\) of size at most \(N^{C_*}\),
the same exact outputs can be computed in
\[
             O\!\left(E\,\frac{\log q_d}{\log N}\right)
\]
Word RAM time including the uniform precomputation (expected
only for the randomized mask sampler). Data are packed by the
sheet index as below, both on input and output. The mask is
implicit via its sampled quotient permutations and the fixed
sheet successor. Output addresses are not expanded into E
individual words: doing so would itself cost Ω(E).
For \(\mathbb F_2\) the bound is \(O(E/\log N)\), optimal for
writing the packed outputs. The lower benchmark only prices writing the prescribed packed
array; no assertion of independently realizable output values
or incompressibility of the answer set is needed.
This is not a packing-speed claim for arbitrary input layouts.

The same scalar circuit, before word packing, has the previously
proved leading ordered products and strict O(E) arithmetic.
The same high-probability sharp **dense-call rank comparator** is
retained. A word-operation upper bound is not a claim that the
comparator itself cannot also use packed representations.

## 1. Pack independent copies of the *whole batch*

Write \(\Gamma=\mathbb Z_{2^b}\) in ordinary binary order.
Let \(L=r\lceil\log_2 p\rceil\) be the encoding length for the
presented field \(q_d=p^r\) in its polynomial basis. In a word of
size W=Θ(log N), choose a power of two \(P=2^t\), the largest
up to a fixed small fraction of W/L, or use P=1 if an element
already uses a constant number of words. Then
\[
             P=\Theta(\max\{1,\log N/\log q_d\}).
\]
Fix a physical slope/intercept/tag/lane (or a canonical
prescribed-edge coordinate on output) and pack consecutive
sets of P sheet coordinates together. Thus write
\(\gamma=Pj+k\) with \(0\le k<P\).
The graph construction from the arbitrary-sheet theorem uses
identity on all macro coset pairs except one, where it uses
\(\tau(\gamma)=\gamma+1\bmod 2^b\). For that one pair the
logical right-hand packed word for a given left j is obtained
by dropping slot 0 from right word j, shifting by one field
element, and appending slot 0 from word j+1 with cyclic wrap.
In the P=1 case this is just a right-sheet address shift.
These steps are constant work, preserve the lane order, and
allow tags to be wired by the same quotient permutation as
before, independently of k.

A thin batch in the proof is not P independent computations
over its own P smallest adjacent columns: it mixes its columns.
Instead form each logical batch from \(2^{b_0'}\) consecutive
high sheet indices j and execute that **whole** batch circuit
in the direct-product coefficient ring
\((\mathbb F_{q_d})^P\). Its P components are independent
copies with constant low index k, with the right input rotation
already performed. Set
\[
                  b_0'=\min(b-t,\ b_0),\qquad b_0=u-d_C-\ell.
\]
If we lose any columns, \(b-b_0=s-u<t\). In that case
s=O(m): either s≤m or s−m=O(log(m+s)). Thus the lost bits
are only \(O(\log m)=o(g)\). When s≫m there are always enough
spare sheets to avoid any loss. All compact-aspect and margin
bounds for the work compiler remain valid after this rounding.
The total Γ size is a power of two, so the high index range
partitions exactly into these shorter batches with no extra
private output slots.

## 2. Word cost of the product-ring gates

For \(q_d=2\), group addition, subtraction and ordered product
on P slots are bitwise XOR, XOR and AND, respectively; fixed
integer scaling is either zero or identity. Over general
presented \(\mathbb F_{q_d}\), use the same direct-product Word
RAM gate implementation as in the pinned [Uznański primary
appendix](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex)
on biadditive packed data. Explicitly, an entire product-ring
element uses \(O_{C_*}(1)\) words. Addition/subtraction tables
operate on small chunks of whole coefficients, with a large
coefficient handled directly by a constant-size modular
operation. For the product, split packed operands into chunks
of at most \(\lfloor\log_2 N/16\rfloor\) bits, even through
coefficient boundaries. For each pair of chunk positions,
tabulate the componentwise field product of the two padded
chunks. A bounded number of such products sum to the full
one by distributivity. The presented field allows polynomial
in \(\log N\) bit computation of each table value by ordinary
field arithmetic. Table generation is \(N^{1/8+o(1)}\) and
fits the output budget. Central integer fixed scales reduce
modulo p and then use the same group-ring operations or an
equivalent replicated constant. Thus a universal integral
gate on the word group costs O(1), with the original fully
ordered product identity intact in every component.

There are now O(E/P) outside matrix cells across the whole
family. Thin generation can again take a smaller fixed tensor
root shape; fixed coefficient matrix materialization and
local sparse tape enumeration from the word theorem fit
the shortened batch volumes, because only O(log m) bits
were lost if a batch needed shortening. The quotient permutation
table \(Q^2D|C|\) and geometry search \(Q^{1+o(1)}\) are
o(E/P) when s≥c m, since \(2^b/P\) grows exponentially.
Also \(2Nw/P=O(E/P)\) packed inputs suffice and all packed
answers can be written in that time. The rare/large fields
where P=1 collapse to the one-field-element work algorithm.
Tabulation is for numerical data field \(q_d\) and is
separate from all combinatorial label fields. The theorem
does not depend on primality of the binary label extension
degree m.

The correct reference point is known optimal packed *dense*
thin arithmetic and the audited arbitrary-sheet sparse
mask; the new part is using independent sheet batches
rather than unpacking their gathered data across mask
vertices. We claim no new dense packed algorithm.

## 3. Slowly growing repeat scale and finite verification

The same proof in fact works whenever
(s/log(m+s)	oinfty). If a shortened batch loses bits,
the above (t=O(log(m+s))) is then (o(u)); when (sgg m)
there is no shortening at all. The quotient table ratio
(2^b/P) still tends to infinity. In this more general regime
the correct dense-call lower remains
(Omega(Emax{1,wmin(s,m)/m})), not automatically Θ(Ew).
In particular (s=lceil(log m)^2ceil) retains a
superpolylogarithmic gap at the supported width.

Run `python3 replay_rr_packed_sheet_tape.py`. The finite replay
packs eight consecutive sheets in each word, with 32 sheets,
three lift tags, genuine local gauge coordinates over F_(2^11),
and ordered M2(F2) products (four bit planes). It checks 1,152
packed outputs against all 9,216 scalar ordered lane entries,
including 144 shifts across the global sheet wrap. Reversing
bank product order fails in 8,016 scalar checks, and dropping
the next-word wrap gives 134 failures. This verifies the
packing/reindexing and local ordered tape, not a measured
asymptotic runtime or a substitute for the primary thin proof.
