# Locally identical integer multiplication tensors of ranks \(2n-1\) and \(n+1\)

For every \(n\ge3\) there are two explicit unital commutative \(\mathbb Z\)-algebras of rank \(n\) that are isomorphic over \(\mathbb Q\), over every \(\mathbb Z_{(p)}\) and \(\mathbb Z_p\), and over every finite ring \(\mathbb Z/m\mathbb Z\). Their multiplication tensors have different exact integral bilinear ranks:
\[
                              2n-1\qquad\text{and}\qquad n+1 .
\]
Every prime-local rank is at most \(n+1\), only one product above the flattening lower bound. Even the whole set of native local algebra isomorphism types cannot recover the global rank. These are structured multiplication tensors, not ordinary square matrix multiplication. No asymptotic-rank separation for the powers of a fixed tensor is asserted.

## 1. A short arithmetic lower bound from the rational diagonal

For any finite-free unital algebra \(A\) over a domain \(R\) with \(A\otimes_R K=K^n\), where \(K\) is its fraction field, let \(c(A)\) be the number of primitive integral idempotents. Then \(R_R(\mu_A)\ge 2n-c(A)\).

Compare an integral formula with the rational diagonal tensor decomposition \(\sum_i\ell_i\otimes\ell_i\otimes e_i\). In the signed joint multiset, partition into connected components of the vector matroid. Their spans form a direct sum, so each component sums to zero separately. For a component with \(j>0\) rational diagonal terms and \(t\) native terms, each of its three factor spans has dimension at least \(j\), while the combined product-tensor span has dimension at most \(j+t-1\). [Lovitz–Petrov, Theorem 4](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/generalization-of-kruskals-theorem-on-tensor-decomposition/515357D904DD4AD1042F37BBCBC95B35) implies \(j+t-1>3(j-1)\) in a connected component, hence \(t\ge 2j-1\). Contracting the component equality with two copies of the integral unit shows that the sum of its rational \(e_i\)'s is an element of \(A\). These sums partition 1 into nonzero integral orthogonal idempotents. There are at most \(c(A)\) components meeting the rational list; native-only components cannot save any terms. Summing proves the bound.

## 2. The pair and its exact tapes

Take distinct ordinary primes \(p_1,\dots,p_{n-1}\), and put \(P=\prod_i p_i\). Define
\[
 A=\{(x_0,\ldots,x_{n-1})\in\mathbb Z^n:\ x_i\equiv x_0\bmod p_i\},\qquad
 B=\big(\mathbb Z[t]/(t^2-Pt)\big)\times\mathbb Z^{n-2}.
\]
The operation on \(A\) is coordinatewise multiplication. A native basis is \(1=(1,\ldots,1)\) and \(e_i=p_iE_i\) for \(i>0\), where \(E_i\) is the coordinate vector. The identities are \(e_i^2=p_i e_i\) and \(e_i e_j=0\) for \(i\ne j\). Multiplying \(x=x_0+\sum_i a_i e_i\) with \(y=y_0+\sum_i b_i e_i\) uses the gate \(x_0y_0\) and, for each \(i\), exactly the two gates \(a_i(y_0+p_i b_i)\) and \(x_0 b_i\) whose sum is the \(e_i\)-coefficient. This gives \(2n-1\) integral products. Every idempotent of \(A\) has rational coordinates in \(\{0,1\}\), and the congruences force all bits equal to the root bit. Thus \(c(A)=1\) and the lower bound matches.

The two-dimensional order \(\mathbb Z[t]/(t^2-Pt)\) is the congruence algebra \(\{(u,v):u\equiv v\bmod P\}\) by evaluation at \(0,P\). It has only two idempotents, zero and one. Its rank is exactly 3 by the same two-product-edge formula and §1, while the \(n-2\) scalar factors of \(B\) cost one each. Globally \(c(B)=n-1\); the lower and upper are both \(n+1\). All three tensor flattenings split integrally on both sides: on either input slice use the other input equal to the integral unit, and for the output flattening use the map \(z\mapsto1\otimes z\) as a section of multiplication.

## 3. Isomorphism before computing rank at every local coefficient ring

At a prime \(p_i\), the \(n-2\) coordinates \(j\ne 0,i\) split from \(A\), since their \(p_j\) are units. The remaining 2-dimensional block has basis consisting of its local unit and \(e_i\), with \(e_i^2=p_i e_i\). The unit multiple \(t\mapsto(P/p_i)e_i\) gives an exact algebra isomorphism from the nonsplit block of \(B\) here. Thus \(A\) and \(B\) are isomorphic over \(\mathbb Z_{(p_i)}\) and over every completion and every prime-power quotient there. At any other prime and over \(\mathbb Q\) all the constraints become trivial, so both are split coordinate algebras. CRT combines the actual isomorphisms at the prime-power factors of any \(m\). The same isomorphism acts on both input spaces and the output space of multiplication.

At \(p_i\), the leftover 2-dimensional block reduces to \(\mathbb F_{p_i}[\epsilon]/(\epsilon^2)\) and needs 3 products. With only 2 products, the two first input forms would be a basis; the constant functional is nonzero on the line killing one of them, leaving an invertible rank-2 slice with just one active gate, impossible. The split \(n-2\) coordinates are additive to this lower bound even for unrestricted mixed formulas: choose \(n-2\) dyad output vectors independent modulo the bad block using the identity slice, project them out, then restrict the other input to the bad block. The identity slice leaves dimension \(n\) at the good primes and over \(\mathbb Q\). This proves all exact local counts, as well as composite quotient ranks by CRT of padded lists.

A further sharp distinction is visible under partial inversion: for any set \(S\) of primes, \(A\) has \(\mathbb Z[S^{-1}]\)-rank \(n+\#\{i:p_i\notin S\}\), since an inverted leaf splits off and the remaining root-plus-leaves is still connected. Its displayed elementary tape uses that count. In contrast \(B\) stays at \(n+1\) as long as at least one \(p_i\) is noninverted, and drops to \(n\) when all are inverted.

## 4. Grouped powers in the growing-parameter regime

The same algebras also give rising tensor-power examples, without claiming a fixed-tensor asymptotic gap. The rational coordinates of \(A^{\otimes j}\) form a grid of \(n^j\) sites. If an integral idempotent exists, its rational entries are bits. Each coordinate fiber is the image under evaluating the other factors at chosen rational coordinate characters, which are integral maps on \(A\); thus that fiber lies in \(A\) and its bits are all equal by connectedness. Moving one index at a time makes the entire grid constant. Hence \(R_{\mathbb Z}(\mu_{A^{\otimes j}})\ge2n^j-1\). The local algebra isomorphisms tensor, and \(R_{\mathbb Z}(\mu_{B^{\otimes j}})\le(n+1)^j\) by tensoring the native tape. Therefore the mate-rank ratio is at least \((2n^j-1)/(n+1)^j\), tending to 2 from below for \(j=o(n)\) as \(n\) grows. This congruence-fiber observation is due to Ultra6. No matching upper for the high-rank power or asymptotic gap at fixed \(n\) is asserted.

## 5. Scope and primary comparison

The classical [Alder–Strassen lower bound](https://doi.org/10.1016/0304-3975(81)90047-2) counts maximal two-sided ideals over fields. Section 1 instead detects integral primitive idempotents even when the rational algebra is already split. [Sheshadri, arXiv:2612.00999, Theorem 4.1](https://arxiv.org/abs/2612.00999) localizes *asymptotic* tensor rank. [Ganz, Hexagon:2612.02756v1 and §2.3](https://hexagonmath.org/pdf/2612.02756v1), already gives a one-slot discrepancy between exact local and global ranks and a localization comparison for grouped powers, and later [Hexagon:2612.05202v1 §12.1](https://hexagonmath.org/2612.05202v1) gives exponential additive discrepancies with vanishing relative gap in that family. The difference here is an explicit **near-factor-two** exact rank discrepancy between algebras in the same local isomorphism class, with all three flattenings split and only one product above the flattening lower bound at every nontrivial local site. [Alasmari, Hexagon:2612.04054v1](https://hexagonmath.org/2612.04054v1) treats diagonal tensors over \(\mathbb Z\); the split coordinate basis of \(A\) does not descend to \(\mathbb Z\). Fresh arXiv, GitHub, and 2025–2026 preprint checks did not find the same whole-tensor local-isomorphism statement or relative exact gap.

