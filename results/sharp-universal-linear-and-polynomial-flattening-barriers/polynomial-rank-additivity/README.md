# A degree-independent generic rank-additivity barrier for polynomial tensor flattenings

28 December 2026. **Theorem (all characteristics, geometric genericity).** Let V be a tensor space with k factors of arbitrary finite dimensions over an algebraically closed field, and let Pi(V) be the supremum of the potency of all nonzero *linear* matrix flattenings out of V, with no bound on their matrix dimensions. Let M(T) be any matrix flattening whose entries are homogeneous polynomials of degree D>=1 in T. Consider the distinct-component rank-additivity criterion of Kothari–Moitra–Wein, arXiv:2411.14344v2 Definition 2.11 and Theorem 2.12. If the criterion holds generically for r>=D pure components, with nonzero generic distinct-term rank, then

    r <= Pi(V) + D - 1.                                      (1)

In particular for complex n x n x n tensors, the 2026 sharp Lovitz upper gives r <= 2 n^2/(n+1)+D-1. Thus NO fixed degree D, or D=o(n), improves the sharp leading 2n range of the rank-additive flattening method for cubes. This applies to every degree, not only the linear case, and even for growing degree the excess allowed by this method is at most D-1. Their previous Theorem 2.12 gave r <= 4^k D^2 n_*, where n_* is the best balanced ordinary matrix flattening size. The new bound replaces the quadratic degree dependence and large multiplicative constant by the exact linear potency plus an additive D-1. It applies for arbitrary aspect ratios and orders, transferring every sharper linear potency bound automatically.

This resolves the fixed-degree **rank-additive** interpretation of the named degree question in their Section 2.4: asymptotically degree cannot raise the leading threshold in uniform 3-tensor spaces. It does NOT rule out rank detection by a polynomial matrix whose rank grows nonadditively, or unrelated polynomial systems, arbitrary circuit algorithms, or other nonlinear rank methods. No actual tensor rank upper bound, numerical, finite-word, or ordinary MM exponent claim.

## 1. Exact coefficient restriction and subcollection rank additivity

Write T=sum_(i=1)^r T_i, with T_i generic pure tensors. By taking the coefficient of z_1 ... z_D in M(sum_(j=1)^D z_j X_j), define the symmetric multilinear distinct-component coefficient map

    Phi(X_1,...,X_D) = [z_1...z_D] M(sum_j z_j X_j).

It is literally linear in each separate tensor X_j: every contributing monomial uses one entry from each X_j. This definition uses coefficient extraction rather than division by D!, hence works in every characteristic. In particular Phi can vanish identically on pure inputs in small characteristic; such zero-rank maps do not furnish the stated rank-additivity criterion and are explicitly excluded. Let s>0 be the generic rank of Phi on D independent pure inputs. This is the maximal pure-input rank because the rank sublevel sets are algebraic. For a generic r-tuple every D-element subtuple has rank s: intersect the finitely many nonempty open conditions with the stated generic additivity condition in the irreducible pure-factor parameter space. The criterion is exactly

    rank(sum_(I subset [r], |I|=D) Phi(T_i : i in I)) = binom(r,D) s.   (2)

The order of arguments does not matter. All repeated-component terms in the polynomial expansion are ignored, as in the actual KMW definition. Matrix rank is subadditive over every field. For ANY subcollection J of the D-element label sets,

    binom(r,D)s <= rank(sum_(I in J) Phi(T_I))
                    + rank(sum_(I notin J) Phi(T_I))
                 <= rank(sum_(I in J) Phi(T_I)) + (binom(r,D)-|J|)s.

Thus rank of that actual partial sum equals |J|s. There is no assumption of independence of the individual image spaces other than the stated full equality; the conclusion follows from rank subadditivity alone.

Fix D-1 of the generic pure components (none when D=1), and take J to be all D-element sets containing this fixed core. There are exactly r-D+1 such sets. Define the actual linear matrix flattening on V

    L(X) = Phi(T_1,...,T_(D-1), X).

Every pure X has rank L(X)<=s since s is the global pure-input maximum of Phi. There is a pure X attaining s (any one of the remaining components in the chosen tuple). Consequently L has pure cap exactly s. Since the literal subcollection sum equals L(sum_(j>=D) T_j), its rank is (r-D+1)s. By the definition of Pi(V), the rank of the image of ANY tensor under L is <=Pi(V)s. Cancelling s proves (1). The argument is finite and uniform in D and r; no asymptotic assumption, output-size restriction, genericity after fixing a nongeneric core or tensor-rank assertion is hidden.

A stronger structural wording is that any rank-additive degree-D map induces a genuine rank-additive degree-one map on r-D+1 generic components (over the rational-function field of the fixed core, or after a generic allowed specialization). The proof above suffices for the numeric potency upper, without relying on a converse or on whether every high-potency linear flattening is rank additive.

## 2. Consequences and exact scope

For real generic components, complexification preserves symbolic ranks and all real generic nonzero minors; the complex potency bound applies. Over every algebraic closure, use the characteristic-free bound in the accompanying linear-flattening theorem. In finite-field pointwise scope only, the same finite subcollection argument applies whenever each summand has a common rank s>0, the full sum is rank additive, and the fixed-core map L has actual pointwise pure cap s. The actual finite-field potency upper then applies. This is not a generic finite-field probability or a geometric rank bound with a pointwise cap.

For complex uniform spaces with k=2m and n above the explicit threshold of the accompanying all-order theorem, (1) gives r<=n^m+D-1; for k=2m+1 it gives r<=2n^(m+1)/(n+1)+D-1. For all growing three-factor rectangles a>=b>=c->infinity, it gives r<=(1+O(1/c))min(bc,a+b)+D-1 by the accompanying rectangular theorem. Hence the same sharp leading barrier persists whenever the degree is lower order than the relevant potency. No claim is made that the generic additive thresholds of the linear extremal witnesses are all attained: for the uniform cube KMW's direct Koszul–Young method gives leading 2n, and their Remark 2.13 transfers linear additivity to every fixed degree by tensor powering in characteristic zero (the distinct terms have disjoint row and column images). That is enough to match the leading cubic upper. We do not extrapolate exact lower bounds at fixed small n or large D.

## 3. Direct primary prior gate and reproduction

Kothari–Moitra–Wein, [arXiv:2411.14344v2](https://arxiv.org/html/2411.14344v2), Definitions 2.11 and Theorem 2.12, directly state distinct-component additivity and the upper 4^k D^2 n_*; their Section 2.4 asks whether rank detection improves with degree, noting the limits of their additive lower bounds. Our theorem answers the rank-additive version, not all rank detection, and the method requires their equality (2). Their Remark 2.13 already credits the tensor-power lower transfer. [Lovitz, arXiv:2610.08504v1](https://arxiv.org/html/2610.08504v1), Theorem 1.2, supplies the sharp complex three-factor potency. Their work and EGOW/GMOW are credited as in the accompanying linear-barrier proofs. Direct pre- and post-proof searches for degree-D tensor polynomial flattening rank-additivity and fixed-core partial-sum bounds located no equal-scope result. This is a bounded primary-literature assessment, not an absolute precedence assertion.

The exact verifier constructs actual rank-one matrix images under independently chosen invertible row/column coordinates, forms homogeneous matrix tensor-power polynomial flattenings via literal ordered coefficient products, checks the distinct-term coefficient using finite symbolic masks, full additivity, all small subcollections and the fixed-core linear map on actual bank components and mixed linear combinations, over several finite characteristics (including 2) and degrees. The verifier is an exact algebraic check, not the general proof. Run bash replay.sh with Python 3.
