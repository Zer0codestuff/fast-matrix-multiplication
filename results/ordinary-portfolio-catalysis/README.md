# Finite returned catalysts for ordinary multiplication portfolios

**22 December 2026**

A width \(a\) denotes the ordinary outer product tensor
\[
 P_a=\sum_{i,j=1}^a e_i\otimes f_j\otimes g_{ij},
 \qquad P_A=\bigoplus_{a\in A}P_a .
\]
Thus a portfolio is a list of independent ordinary multiplication calls \(\langle a,1,a\rangle\). We compare lists \(A,B\) of positive integers with equal total width. Write \(AC\) for the list of all products \(ac\), with multiplicity. A *width packing from \(A\) to \(B\)* partitions \(B\) into groups of sums given by \(A\).

The theorem characterizes finite returned geometric catalysts for \(P_A\) to \(P_B\). When one exists, a width list \(C\) supported on the input primes already suffices: there is a literal packing from \(AC\) to \(BC\). Hence the conversion is exact over the integers and works in ordered arithmetic over any associative ring. The geometric comparison is over the algebraic closure of any base field. This is a relative conversion theorem for the specified portfolios, not an absolute rank or exponent bound.

## Criterion

Cancel matching copies of identical widths before applying the tests. Identical original lists convert trivially. Below \(A,B\) mean the nonempty, disjoint residual lists, and \(\mathcal P\) is their prime alphabet. Write \(v_p\) for the integer \(p\)-valuation.

1. **Real tests.** For \(u>1\), \(\sum_A n^u>\sum_B n^u\); for \(0<u<1\), reverse the inequality. Also \(\sum_A n\log n>\sum_B n\log n\). For each \(p\in\mathcal P\) and \(c,\beta\ge0\), require
   \[
   \sum_{n\in A} n^{-c}e^{-\beta v_p(n)}
     <\sum_{n\in B}n^{-c}e^{-\beta v_p(n)} .
   \]
   In particular, \(|A|<|B|\).
2. **Tropical tests.** Require \(\max A>\max B\). For every \(p\in\mathcal P\) and every nonzero pair \(c,\beta\ge0\), let \(s_p(n)=c\log n+\beta v_p(n)\); require \(\min_A s_p\ge\min_B s_p\).
3. **Mixed contacts.** At equality in the last test with \(c>0\), let \(A_0,B_0\) be the two minimizing lists. Require
   \[
   \sum_{b\in B_0}z^{v_p(b)}-\sum_{a\in A_0}z^{v_p(a)}>0\qquad(z>0).
   \]
4. **Pure-prime contacts.** At equality for \(c=0,\beta>0\), let \(e\) be the common minimum \(p\)-valuation. The first unequal count of widths, in order of increasing valuation, must favor \(B\). Divide the \(e\)-layer on both sides by \(p^e\), obtaining lists \(A_0,B_0\), and set \(g(c)=\sum_{B_0} n^{-c}-\sum_{A_0} n^{-c}\). Require \(g(c)>0\) for \(c>0\). If the two bottom counts are equal, also require \(g(c)<0\) for \(c<0\) and \(g'(0)>0\).

These conditions are necessary and sufficient. The [full proof](PROOF.md) includes geometric-to-native replacement, the strict comparison theorem, and the two kinds of boundary ties. The finite computations are checks of exact examples and of the residue and packing steps, not substitutes for the quantified proofs.

**Small example.** Widths \((6,9)\) cannot pack \((2,2,3,8)\): the item 8 would have to go in the width-9 bin, leaving a gap of one. With \(C=(1,2)\), bins \((6,9,12,18)\) receive \((6),(4,3,2),(8,4),(16,2)\). The bottom 2-valuation layers have equal counts and different widths, so strict tropical comparison alone does not detect this conversion.

**Computability.** The criterion gives a decision procedure, under the December 2026 real-exponential-field theorem. It also gives a computable bound on native catalyst size as a function of total input width; it does not give a practical complexity bound. See the last section of the proof. The result is confined to ordinary width portfolios, not the [general catalytic restriction problem](https://harjassand.github.io/research/catalytic-tensor-conversion/).

## Exact replay

Requires only Python 3 and the standard library.
```sh
set -o pipefail
shasum -a 256 -c SHA256SUMS && python3 -B verify.py | cmp - verified.json
```
