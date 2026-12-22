# Frobenius dichotomy for all commutative multiplication powers

Let \(A\) be a finite-dimensional commutative unital algebra over any field, let \(a=\dim A\), and take geometric ranks over the algebraic closure. For any fixed order \(m\ge3\), write \(M_{A,m}\) for the tensor evaluating \(f(x_1\cdots x_{m-1})\) on \(m-1\) copies of \(A\) and one copy of \(A^\vee\). Then for grouped Kronecker powers:
- If \(A\) is Frobenius, \(cR(M_{A,m}^{\boxtimes q})=a^q\) for every \(q\).
- Otherwise, \(cR(M_{A,m}^{\boxtimes q})=(2-o(1))a^q\), with exponentially small relative error. If a geometric local factor has socle dimension \(s\ge2\), the explicit lower is
\[
 cR(M_{A,m}^{\boxtimes q})\ \ge\
 a^q \left(2-2\exp\!\left[-\,q(s-1)^2/(2a^2)\right]\right).
\]
- If \(A\) is smoothable, precisely the same statements hold with actual smoothable rank in place of actual cactus rank, and geometric border rank is \(a^q\) in **both** cases.

Thus actual scheme ranks normalized by width converge either to one or to two, with no intermediate limiting constant on the powers of any finite commutative multiplication algebra. This concerns actual schemes, not their closed secant or border cactus loci, and does not change ordinary square matrix multiplication ranks or exponents.

## 1. The actual lower bound uses the maximum multiplication-pairing rank

For any finite commutative \(B\) put \(p(B)=\max_\ell\operatorname{rank}[(x,y)\mapsto\ell(xy)]\). Then the actual Segre cactus rank of \(M_{B,m}\) is at least \(2\dim B-p(B)\). Over the algebraic closure, a finite spanning scheme gives actual coordinate tables \(\alpha_1,\ldots,\alpha_{m-1},\gamma\) with a single coefficient functional on their commutative coordinate algebra. In each input choose an invertible physical element with unit encoded value. The intersection of these finitely many nonempty residue opens with the nonempty physical unit open exists. Pull that element through the physical multiplication, counteract the product in the output functional slot, and absorb the encoded unit factors into the coefficient functional. All input tables now take 1 to 1. Normalize an output chart unit with \(\gamma(\ell)=1\) as well. Concision of every original leg makes every table injective.

If \(\alpha_1(x)=\gamma(f)\) belongs to the intersection of those two image spaces, evaluate against \(\alpha_2(y)\) and insert 1 in every remaining input slot. This gives \(f(y)=\ell(xy)\). Thus the intersection maps injectively into the image of the multiplication pairing for \(\ell\). Its dimension is at least \(2\dim B-L\) in a length-\(L\) scheme algebra, proving the bound. There is no assumption of Frobenius, reducedness, or smoothability of that representing algebra.

## 2. A small socle block forces an exponential pairing deficit

The multiplication-pairing space of \(A\) consists of the maps \(A\to A^\vee\) arising from \(\ell(xy)\). The space for \(A^{\otimes q}\) is the grouped tensor product of \(q\) such spaces, because pure product functionals linearly span the full dual. Over the algebraic closure an Artinian commutative algebra decomposes into local factors, and is Frobenius exactly when every local socle is one-dimensional. If \(A\) is not Frobenius, choose \(U\) the \(s\)-dimensional socle in one local factor. Every pairing sends \(U\) into the same \(W\) of dimension one, spanned by that factor's residue functional: \(u y=\rho(y)u\) for \(u\in U\).

For a threshold \(k\), take the subspace of \(A^{\otimes q}\) spanned by products with at least \(k\) coordinates in \(U\). Every tensor-power pairing sends it into the subspace of \((A^\vee)^{\otimes q}\) with at least \(k\) coordinates in \(W\). This holds for pure maps and hence their linear span. Split each source and target by any chosen complement; the exact dimension bound is
\[
 p(A^{\otimes q})\ \le\
 \sum_{j<k}\binom qj s^j(a-s)^{q-j}
  +\sum_{j\ge k}\binom qj(a-1)^{q-j}.
\]
Divide by \(a^q\). These are opposite binomial tails with means \(s/a\) and \(1/a\) per coordinate. Choose \(k=\lceil q(s+1)/(2a)\rceil\). Both deviations are at least \((s-1)/(2a)\) from their own mean, with the strict side handled by \(j<k\). The usual Bernoulli exponential-moment proof (or Hoeffding's inequality) bounds the sum by \(2\exp[-q(s-1)^2/(2a^2)]\). This proves the claimed lower, uniformly independently of characteristic.

## 3. Upper bounds realize actual schemes

For a Frobenius algebra \(B\), products in \(B\) and the nondegenerate pairing identify the output-dual tables with \(B\) itself. The tables start with units and ordinary coordinate ratios therefore give a scheme of length at most \(\dim B\). The opposite bound is any concise flattening. Tensor powers of a Frobenius form remain nondegenerate, so this applies to all powers.

For general \(B\), use the trivial extension \(R=B\oplus B^\vee\) with multiplication \((b,\phi)(c,\psi)=(bc,b\cdot\psi+c\cdot\phi)\). Use its Frobenius functional evaluating the dual part at 1. Encode the inputs in \(B\) and \(f\) as \((0,f)\). Add a nonzero scalar linear form times the unit in the last slot; this does not change a coefficient since products entirely in \(B\) have coefficient zero. All tables have unit values, giving actual cactus rank at most \(2\dim B\). Taking \(B=A^{\otimes q}\) proves the upper. If \(B\) is smoothable, its trivial extension is smoothable because the operation is finite-free in families and the split generic version is a product of length-two curvilinear algebras. Lift the actual chart ratios into a smoothing, perturbing one lift by a parameter multiple of an element separating generic split points. The resulting generated DVR subalgebra is finite free of the full length, generically the full smoothing algebra; its special fiber contains the ratio image via the reduction surjection. Thus the same upper holds for actual smoothable rank, and the length-\(\dim B\) Frobenius upper also holds when \(B\) is both Frobenius and smoothable. Smoothability is preserved by tensoring free smoothing families. Such a smoothing of \(A\) also proves geometric border rank \(a^q\) by evaluating the multiplication tensors along it; flattening supplies the reverse inequality.

## 4. Prior gate, consequences and replay

Standard Frobenius/non-Frobenius duality and actual-span models: [Jagiełła–Jelisiejew, 2026 §4](https://arxiv.org/html/2604.24879v1). [Ganz, December 2026 §§8–9](https://hexagonmath.org/pdf/2612.04058v1) studies principal modules, compatible smoothability and the minimal-border rank locus of binding tensors. [Christandl–Gesmundo–Jensen, 2019](https://arxiv.org/abs/1801.04852) already establish strict submultiplicativity for cactus rank generally. The finite-width dichotomy is not that earlier general nonmultiplicativity statement, not an ordinary-rank regularization result, and not an assertion that a non-Frobenius algebra is nonsmoothable. Indeed a smoothable square-zero algebra of dimension 3 yields the factor-two side. Fresh 22 December 2026 primary arXiv/GitHub/2025–26 preprint searches found no identical criterion for normalized actual ranks across every fixed commutative algebra. The elementary matrix-space mechanism is the tensor-power amplification of a shrunk subspace, applied here to the actual-scheme lower bound, not a new algorithm for noncommutative rank.

The exact finite replay checks the pure map constraint over several small fields, the dimension cut by literal degree-lexicographic enumeration, binomial integer bounds, and one nonlocal example with a field component and a non-Frobenius component. Run 'set -o pipefail; shasum -a 256 -c SHA256SUMS && python3 -B verify.py | cmp - verified.json'. The proof is field-geometric and not limited to those fixtures.

