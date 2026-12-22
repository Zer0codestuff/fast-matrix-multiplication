# Width-two bank correction in every fixed positive data characteristic

This replaces only the data-linear correction in
[the width-two compiler](RR-WIDTH2-LINEAR-COMPILER.md), leaving the
same \(Q=3^m\) mask, same bank keys, same preselected matches, and
same \(Q^3+O(Q^{3-.012})\) ordered data-times-data gates. For a unital
associative ring of fixed positive characteristic \(h\) the total
scalar work is \(O_h(Q^3(\log Q)^{\max(1,v_3(h)+1)})\).
The prior \(O(Q^3\log Q)\) bound still applies when 3 is invertible.
No division by 3 is used on the 3-primary factor. No finite
characteristic assumption is made on the *labels* beyond the same
\(Q=3^m\) as in the previous theorem.

Even simpler pregates than the earlier Fourier verification suffice:
each \(k\)-point match requires two sums of \(k\) lane-zero inputs,
and there are exactly \(Q^3/k\) matches. This costs \(<2Q^3\)
additions over any ring. Inputs reused at different matches are
charged at every use. The interesting part remains the full
bank-to-output cost, not the matching sums.

## 1. Local algebra with bounded overflow

For \(T\cong(\mathbb Z/3)^D\), regard (4) in the width-two theorem
as coefficient-vector convolution, with the fixed coefficients
at indices \(-\delta\). Let \(g_i\) be the commuting group
generators and set \(x_i=g_i-1\). Their change of basis is the
tensor product of the triangular \(3\times3\) integer transforms
\((1+x_i)^j\) and \((g_i-1)^j\), \(j=0,1,2\). These transform
each vector in \(O((D+1)3^D)\) integer linear work.
In this basis
\[
             x_i^3=-3x_i-3x_i^2,\qquad
             x_i^4=9x_i+6x_i^2.
\]
Assume the data ring is annihilated by \(3^b\). In multiplying
two inputs of coordinate degrees in \(\{0,1,2\}\), let \(J\)
be the exact set of coordinates where their degrees sum to
at least 3. Every reduced coefficient is divisible by \(3^{|J|}\),
so all \(J\) of size at least \(b\) are identically zero.
For each remaining \(J\), enumerate the at most \(3^{|J|}\)
ordered degree pairs in those coordinates and slice the two
inputs there. On the other coordinates, take a truncated
product (discard any overflow). Multiply its coefficients by the
prescribed central reductions of \(x_i^3,x_i^4\) on \(J\) and
scatter-add. The subsets/ordered pairs are a disjoint
partition before reduction, including all signs and no
overlap. There are \(O_b((D+1)^{b-1})\) slices, each living on
a grid with at most \(3^D\) positions. The order of scalar
kernel times variable bank value remains unchanged.

## 2. Truncated matrix convolution by ranked multiset zeta

On a grid of \(f\) free coordinates in \(\{0,1,2\}\), write
\(|u|=\sum u_i\), \(u!=\prod u_i!\), and analogously
\(\binom ua=\prod\binom{u_i}{a_i}\).
The coefficient at \(u\) of a truncated product
\(\sum_e K_{t,e}F_{e,i}\) is
\(\sum_e\sum_{a+b=u}K_{t,e}(a)F_{e,i}(b)\).
Perform ranked zeta in each slot by
\[
   \widetilde K_j(u)=\sum_{a\le u,\,|a|=j}\binom ua\,a!\,K(a),
   \quad
   \widetilde F_j(u)=\sum_{a\le u,\,|a|=j}\binom ua\,a!\,F(a).
\]
These are entrywise Kronecker transforms; one slot's matrix
costs a bounded number of fixed central scalings and adds.
At each \(u\), form \(\sum_{j+k=\ell}\widetilde K_j(u)
\widetilde F_k(u)\) for every \(\ell\) by multiplying the fixed
\(|M|\times R\) and varying \(R\times Q^2\) matrices. Apply
coordinatewise inverse zeta with weights
\((-1)^{|u|-|v|}\binom uv\), extract \(\ell=|u|\), divide
by \(u!\). The last divisor is a power of 2 and hence a unit
modulo \(3^b\).

To see why this is exact, use a labelled multiset of
\(u_i\) distinct formal slots for each coordinate i. Inverse
zeta keeps pairs of subsets whose union is all slots;
their sizes sum to \(|u|\), so they are disjoint. For slice
degrees \(a+b=u\) the number of ordered allocations is
\(\binom ua\); their input factorials yield \(u!\).
This proves the formula for coefficients over every data
ring where 2 is a central unit, without dividing by the total
number of group points. Its subset analogue is the standard
ranked-zeta method of [Björklund, Husfeldt, Kaski and Koivisto,
*Fourier meets Möbius*](https://arxiv.org/abs/cs/0611101);
the labelled-multiset scaling and overflow are proved here.

Each \(u\) needs \(O((D+1)^2)\) fixed-varying dense matrix
calls, costing \(O((D+1)^2 |M|Q^2)\) by the same strict
asymmetric gap proved in the width-two theorem. The
transforms and degree bookkeeping cost no more:
the input/output matrix sizes are \(O(|M|Q^2)\), and a
separable transform over the blocks at each of \(O(D+1)\)
ranks has \(O(D+1)\) stages. A slice therefore costs
\(O(Q^3(D+1)^2)\) because \(3^D=Q/|M|\). The overflow
enumeration gives \(O_b(Q^3(D+1)^{b+1})\); inverse basis
conversion is cheaper. No multiplication of two varying
values occurs in this calculation.

## 3. Composite characteristic, replay, and scope

If \(h=3^b h'\) with \((3,h')=1\), use the fixed central
CRT idempotents of \(\mathbb Z/h\) on the bank **after** it
has been evaluated over the original ring. On the
3-primary component use §§1–2 and on the complementary
component the earlier FFT correction. Sum the two
corrections. Compute all originally priced bank, shared and
private ordered products once only over the original ring.
In particular the CRT step does not multiply the counted
number of data-products by two. This includes rings with
\(3=0\) and more generally all finite characteristics fixed
independently of \(Q\); no claim for characteristic zero
when 3 is a nonunit.

Run `python3 replay_rr_width2_primary_convolution.py`.
The code uses modular arithmetic and seven exact matrix
convolutions with moduli 3, 9, 27, 81, 243, grid dimensions
0–4, verifying 2,265 output coefficients against direct
ordered group convolution. The fixture varies both charges:
one bank is a fixed \(3\times4\) matrix-valued integer
kernel and the data is \(4\times5\). The asymptotic
dense arithmetic count is justified separately by the
published fixed-sided theorem and the explicit width gap,
not by the finite direct evaluation of those subcalls.
