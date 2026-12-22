# C893 · Optimal leading count up to the polynomial thin exponent (1/4) log₂(4/3)

**Candidate strengthening of C892; pending independent audit.** For every fixed \(0<\alpha<\frac14\log_2(4/3)=0.10375937\ldots\), uniformly for integer \(1\le w\le N^\alpha\), ordinary dense \((N\times w)(w\times N)\) has a deterministic explicit exact signed-ternary bilinear circuit over every associative unital ring, using at most \(N^2+O_\alpha(N^{2-\eta})\) ordered data products for some \(\eta>0\). The leading constant 1 matches output flattening over fields. This is a count of **data products**, not of additions, runtime, square MM or any border-rank statement. It supersedes the less efficient dense bank of C892 §§2–3, while using C892 §1 unchanged.

## 1. Do not send all low-weight supports to the pool

Let \(G=\mathbb F_2^L\), \(N_0=2^L\), and let \(C\le G\) be a binary linear code of even dimension \(d\) such that each codeword has weight at most \(L-d\). Write \(k=2^d=m^2\). For any row-column difference t in G, define the single fixed bank of allowable crossing differences
\[
  S=S(C)=\{t:\exists\,c\in C\setminus\{0\},\ 
                      \operatorname{supp}(c)\subseteq Z(t)\},
  \qquad Z(t)=\{j:t_j=0\}.
\]
Thus only zero-coordinate sets **containing an actual support** of the chosen code are billed, not all sets of some specified size. The exact union bound gives
\[
             |S|/N_0\le \Psi(C):=\sum_{0\ne c\in C}2^{-\mathrm{wt}(c)} .
\]
This allows some small supports if there are few.

For \(t\notin S\), take \(H_t\) to be the image of C by mask multiplication \(c\mapsto t\cdot c\) (coordinatewise bit AND). The map is linear and injective because its kernel would be a nonzero support contained in \(Z(t)\). For each nonzero \(h=t\cdot c\), the label \(t+h\) is zero on all of \(\operatorname{supp}(c)\) (including any originally zero positions), so lies in S. For \(t\in S\), choose one actual nonzero codeword \(c\) with \(\operatorname{supp}(c)\subseteq Z(t)\). Freeze its support and take any binary \(d\)-dimensional subspace of the complement: at least \(d\) coordinates are free by the maximum-weight restriction. All \(t+h\) of this subgroup stay in S. Thus for **every** t there is a size-k subgroup \(H_t\) with \(t+(H_t\setminus0)\subseteq S\), including the exact case of injected rank on the boundary of S.

As before, for each t run the C892 §1 signed-ternary tape on each coset matching \(a\mapsto a+t\) for \(a\) in one coset of \(H_t\). Every desired dense coordinate fixes a unique t and coset; the crossing coordinates all have differences in S. The paid data products are bounded by
\[
       N_0^2\left(1+\frac{w-1}{2^{d/2}}+w^2\Psi(C)\right),
       \qquad w\le 2^{d/2}+1 .
\]
A global bank uses at most \(w^2\) ordinary monomials per physical pair of difference in S, independent of which coset matching requests it. No factor arithmetic depends on a nontrivial scalar in either GF(2) or the affine-word label field.

## 2. A small weighted enumerator and a large complement simultaneously

Let \(c_0=\log_2(4/3)\) and choose a rational \(\gamma\) sufficiently close to \(c_0/2\), with \(0<\gamma<2/9\). Set \(d\) to the greatest even integer at most \(\gamma L\). Start from a uniformly random binary \(d\times L\) matrix \(M\), not yet required to have full rank. For each nonzero \(\lambda\in\mathbb F_2^d\), the word \(\lambda M\) is a uniform \(L\)-bit string, independently across columns, so
\[
 \mathbf E\, W=(2^d-1)(3/4)^L,\qquad
 W=\sum_{\lambda\ne0}2^{-\mathrm{wt}(\lambda M)} .
\]
Let \(Z\) count nonzero \(\lambda\) with weight \(>L-d\). Their count expectation by symmetry of binomial tails satisfies
\[
 \mathbf E\,Z
  \le 2^{d-L}\sum_{j<d}\binom Lj
  \le 2^{-\,(1-\gamma-H_2(\gamma))L}.
\]
The exponent \(1-\gamma-H_2(\gamma)\) is positive throughout \(\gamma<2/9\): \(H_2(2/9)<7/9\) by the integer inequality \(9^9<2^9 7^7\). The targeted \(c_0/2\) is <2/9 by \((4/3)^9<2^4\). Hence for large L the exact initial potential
\[
                     \mathbf E\!\left[\frac{W}{2\mathbf E W}+Z\right]<1
\]
guarantees an outcome with \(Z=0\) and \(W<2\mathbf E W\). Redo using conditional expectation for a deterministic explicit construction: fix the entries of M one by one, keeping a choice not increasing the conditional potential. For a fixed \(\lambda\), each column is either a known parity or an independent fair bit under the partially assigned M, so the conditional weight is a fixed offset plus a binomial variable. Its \(2^{-\mathrm{wt}}\) expectation and strict upper tail both have exactly computable rational values. Enumerating all \(2^d-1\) nonzero \(\lambda\) is polynomial in \(N_0=2^L\); conditional probabilities have \(O(L+d)\)-size numerators/denominators up to polynomial factors when summed. No mistake arises from correlations between different \(\lambda\): the potential is a sum and needs only the one-\(\lambda\) distributions. At the end \(Z=0\). Because \(W<2(2^d-1)(3/4)^L<1\) for large L, no nonzero \(\lambda\) can map to zero. The rows of M are independent, their row span C has dimension d, and
\[
                     \Psi(C)=W<2^{1+d-c_0 L}.
\]
In particular we have both the desired bank density and enough complement for every word (not merely an average distance condition).

## 3. Uniform in width and all outer dimensions

For any given \(\alpha<c_0/4\), take \(\alpha<\beta<c_0/4\) and rational \(\gamma\) sufficiently near \(c_0/2\) so \(2\beta<\gamma<c_0-2\beta\) and \(\gamma<2/9\). For grid side \(N_0=2^L\), all \(w\le N_0^\beta\) eventually satisfy \(w\le2^{d/2}+1\), and have count
\[
          R\le N_0^2\left(1+O_\alpha\left(
            N_0^{\beta-\gamma/2}
            +N_0^{2\beta+\gamma-c_0}\right)\right).
\]
Both powers are negative by the strict inequalities. For general N choose fixed \(\alpha/\beta<\kappa<1\) and the largest *power of two* \(N_0\le N^\kappa\); \(N^\kappa/2<N_0\le N^\kappa\). Then \(w\le N^\alpha\) guarantees \(w\le N_0^\beta\) eventually. Split only the outer axes into blocks of side \(N_0\) and zero-pad their remainders. There are \(\lceil N/N_0\rceil^2\) block pairs and no accumulation between them because the full inner width is solved in each. Relative overhead from padding is \(O(N^{-(1-\kappa)})\), and the grid relative overhead is \(O_\alpha(N^{-\kappa\theta})\) for \(\theta=\min(\gamma/2-\beta,c_0-\gamma-2\beta)>0\). Thus the theorem holds uniformly on the full integer range with \(\eta=\min(1-\kappa,\kappa\theta)\). Besides the power-of-two grid interpolation, finite small N can always use the naive algorithm; width 1 already costs exactly \(N^2\). C892's affine-incidence masked strip geometry is separate and not automatically improved by this dense code.

## Verification and comparison boundary

fmm_C893_weight_enumerator_exact.py computes the potential exactly, checks every fixed-bit conditional-expectation averaging identity, verifies full rank and the strict enumerator bound, and enumerates exact bank densities by inclusion–exclusion for four code fixtures. It exhausts all 4,096 differences at L=12 and stages both branches of the subgroup construction at larger L. The ordered signed-ternary tape is unchanged and separately replayed in C892. This deterministic proof uses arbitrary-bit labels and no random algorithm for performing data multiplication.

[Lee v2, Theorem 1.1](https://arxiv.org/html/2612.07975v2) proves quadratic-order rank for the broader fixed polynomial exponents \(\alpha<0.172\ldots\), with a multiplicative constant depending on \(\alpha\), over any field. By cyclic matrix-tensor permutation those are matched commutative-field dimensions; this theorem optimizes the **leading 1** in a narrower range, and gives exact coefficient and noncommutative-ring scope in the stated input orientation. [Brockett–Dobkin 1976](https://doi.org/10.1137/0205041) uses multiplication and division by two and is cited by Lee for \(N^2+o(N^2)\) in the subpolynomial width range in non-binary characteristic. Neither result alone makes a priority claim justified; further matching literature search is prudent. No inference about larger exponents, general square exponent, or arithmetic time.
