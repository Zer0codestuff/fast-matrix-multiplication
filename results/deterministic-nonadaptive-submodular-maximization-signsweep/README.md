# Deterministic nonadaptive submodular maximization beyond 1/4: coarse threshold derandomization of the SignSweep certificate

Local research candidate, December 29, 2026. **Pure value-oracle theorem.** No software/hardware performance, sampling construction, or Gaussian implementation is claimed. We use only the published mathematical existence of a small universal set family. This bypasses neither the exponential lower bound on *queried-output* families nor the current randomized nonadaptive optimum. The output need not be queried.

## Result and direct comparators

For each fixed epsilon in (0,1/10), a deterministic algorithm, with one polynomial-size batch of value queries specified solely by n and epsilon, returns a set of value at least (sqrt(2)-1-epsilon) OPT for every nonnegative submodular function f on n elements. In the fixed-family oracle model the number of queries is n^(O(eta^(-4) log(1/eta) ell)), where k=2^ell, h=1/k<=epsilon/280, eta=epsilon h/(4 ell); thus n^(soft-O(epsilon^(-8))). No post-output evaluation or adaptive oracle call. The family is independent of f. We do not claim a practical query exponent.

Direct prior:
- Adamczyk, Ueltzen, Vondrak, *Optimal universal sets for submodular functions*, [arXiv:2611.23637v1](https://arxiv.org/html/2611.23637v1), November 18 2026, Theorems 1.1 and 1.2. Theorem 1.1 gives 1/4-epsilon for a universal queried-output family; the remark establishes the 1/4 ceiling for that restricted output model. Theorem 1.2 is the sole universal-family input used here. No attempt to construct or implement its underlying distribution, and no new result on that construction.
- Graur, Gupta, Pittu, Svensson, *Non-Adaptive Submodular Function Maximization*, [arXiv:2612.43047v1](https://arxiv.org/html/2612.43047v1), December 26 2026. Introduction identifies the previous deterministic guarantee as 1/4-epsilon; Theorem 1.1 gives a randomized sqrt(2)-1 algorithm. Their Lemma 3.4 is the SignSweep certificate and their Lemma 3.8 / Appendix A.4 gives the analytic dual, fully credited below. Section 1.1 additionally announces an optimal **randomized** ratio 2(sqrt(39)-6), around .489995. We do not assert matching that optimal randomized result. The new ingredient is deterministic coarse dyadic threshold derandomization of the positive and negative certificate inequalities, not a new random SignSweep analysis. Current targeted arXiv/GitHub searches found no equal-scope deterministic result above 1/4; this is a novelty assessment, not an exhaustive guarantee. Quantitative theorem assumes the named prior Theorem 1.2 as stated.

## 1. Coarse threshold families and deterministic algorithm

Let ground set V=[n]; handle n<=1 directly. Let D be the distribution whose fixed polynomial-size support is guaranteed by AUV Theorem 1.2: for every nonnegative submodular g on V,

(1-eta) E_U g <= E_D g <= E_U g.  (1)

Here U is the uniform distribution on subsets of V. The probability notation is used only to prove that a suitable member of a fixed finite family exists. No random choices are used by the algorithm and it does not need distribution weights. No new construction of D is required.

Enumerate all ell-tuples (S_1,...,S_ell) from that support. Label vertex v by binary integer L_v=sum_{j=1}^ell 2^(ell-j) 1[v in S_j], lying in {0,...,k-1}. Sort vertices by label, breaking ties by fixed index. Query every prefix of every such permutation, all in one batch. For permutation pi let g_i=f(P_i)-f(P_(i-1)). Give its positive-marginal sign set T_pi={pi_i:g_i>0} the certificate C_pi=f(empty)+sum g_i^+. Submodularity proves f(T_pi)>=C_pi by inserting its elements in pi order (Graur et al Lemma 3.4). Return the T_pi with maximum certificate, ties fixed. This is a deterministic function of the single transcript. Query count at most (n+1)|supp D|^ell. The result is a fixed-family deterministic oracle bound; the family from the public theorem is the input, not a new uniform finite-bit sampler.

For analysis only, view the tuple as independently D-distributed, and condition on all but one bit. A set of the form {v:L_v<q_v} with fixed integer thresholds q_v has membership monotone nonincreasing in every bit, so conditional on the other bit sets it is exactly C union (E minus S_j), where C,E are disjoint fixed subsets. Consequently g(S_j)=f(C union (E minus S_j)) is nonnegative submodular (complement, restriction and adjoining fixed elements preserve submodularity). Apply (1) successively to each bit, conditioning on the others, to obtain

(1-eta)^ell E_IID f({v:L_v<q_v}) <= E_Dtuple f({v:L_v<q_v}) <= E_IID f({v:L_v<q_v}). (2)

IID here means every vertex receives an independent uniform k-label. Let gamma=ell eta. The additive error in (2) is at most gamma OPT, by Bernoulli's inequality and nonnegativity. The thresholds can differ between prescribed subsets of vertices. This is the key compositional fact; only set values of this special form, not arbitrary marginal-sign statistics, are approximated.

## 2. Finite-difference positive and negative certificates

Normalize OPT=1 (the zero function is immediate). Let A be a maximizing subset, B=V minus A, a=f(empty), b=f(V), M=1-a, N=1-b. Define H(s,t) as expected f on an independent subset with probabilities s on A and t on B. Along each coordinate separately, H is concave, because every mixed partial derivative of the multilinear extension is nonpositive. Write p_i=H(ih,ih), t_i=ih, z_i=p_i-((1-t_i)a+t_i b). The diagonal H(t,t) is also concave and takes values in [0,1]; z_i in [0,1], and z_0=z_k=0.

Let R_i={v:L_v<i}, P_i=R_i minus R_(i-1). In the actual sorted permutation denote by U_i,V_i the expectations (over the finite tuple distribution) of respectively sum of positive and absolute negative marginals in block P_i. Both are nonnegative. Let ptilde_i=E_Dtuple f(R_i). Then U_i-V_i=ptilde_i-ptilde_(i-1) exactly.

Move all A members of the block last: every actual A marginal is at least its marginal with all B members of the block already present and preceding A members unchanged. Move all B members of the block first: every actual B marginal is at most its marginal with no A members of the block present and preceding B members unchanged. Telescoping and positive/negative truncation show, for any labeling and tie order, that

sum_{P_i} g_v^+ >= f(R_i)-f(R_(i-1) union (B intersect P_i)),
sum_{P_i} g_v^- >= f(R_(i-1))-f(R_(i-1) union (B intersect P_i)). (3)

The mixed set on the right has A threshold i-1, B threshold i, both of the form (2). Thus, with m_i=H(t_(i-1),t_i),

U_i >= p_i-m_i-gamma; V_i >= p_(i-1)-m_i-gamma;
ptilde_i=p_i+e_i, -gamma<=e_i<=0. (4)

By concavity in the A coordinate, for i<k,
p_i-m_i >= [h/(1-t_i)](H(1,t_i)-p_i) >= h(M-z_i/(1-t_i)),
using H(1,t)>=1-t+t b. By concavity of the B coordinate, for i>1,
p_(i-1)-m_i >= [h/t_(i-1)](H(t_(i-1),0)-p_(i-1)) >= h(N-z_(i-1)/t_(i-1)),
using H(t,0)>= (1-t)a+t. Therefore

U_i>=h(M-z_i/(1-t_i))-gamma (i<k),
V_i>=h(N-z_(i-1)/t_(i-1))-gamma (i>1). (5)

All signs and endpoint exclusions are necessary. Empty blocks cause no difficulty.

## 3. Integrating the approximate dual constraints

Let z be the piecewise-linear interpolation of z_i and u=U_i/h, v=V_i/h in interval (t_(i-1),t_i). From the exact drift and (4),

u>=M-N+z'-gamma/h everywhere except knots. (6)

Set phi=1-1/sqrt(2), so phi>1/4 and 1-phi<3/4. Our h<=1/32 ensures each dyadic interval meeting [phi,1-phi] has endpoints in [1/8,7/8]. The secant slopes of p on such intervals lie in [-8,8]: concavity bounds them above by the secant to 0 and below by the secant to 1, each absolute bound following from 0<=p<=1. Thus |z'|<=9. The denominators t,1-t at both interval endpoints and in the interval are >=1/8. Since 0<=z<=1, each replacement of an endpoint quotient z_i/(1-t_i) or z_(i-1)/t_(i-1) by the corresponding interpolated ratio incurs absolute error at most (9*8+64)h=136h. From (5), and then the exact drift with v, on the middle interval:

u>=M-z/(1-t)-E,
u>=M+z'-z/t-E,
E=140h+2gamma/h. (7)

For the left interval (6) also holds with the larger error E; on the right u>=0. We now use exactly the analytic weight from Graur et al Appendix A.4, not a new bound on their variational problem: r(t)=(1-2t^2)/(4t(1-t)) on [phi,1-phi]. It lies in [0,1], has r(phi)=1, r(1-phi)=0, and r'=-(1-r)/(1-t)-r/t. Weight the first inequality in (7) by 1-r, the second by r. This gives u>=M+(rz)'-E on the middle. Integrate (6) on [0,phi], this inequality on the middle, and u>=0 on the right; boundary terms cancel exactly because z(0)=0. Hence

integral u >= M/sqrt(2)-phi N-E.

Adding a= f(empty), the average certificate is >=sqrt(2)-1+phi(a+b)-E >=sqrt(2)-1-E. Choose dyadic h<=epsilon/280 and h>epsilon/560 (take first power-of-two denominator satisfying the bound), eta=epsilon h/(4 ell); then E<=epsilon. Max certificate across enumerated tuples is at least its weighted average, proving the theorem. No queried-output assumption is used; only the sign-set proof certifies the actual chosen output.

## 4. Exact checks and scope

`verify.py` uses only integer/rational combinatorial enumeration, no distribution construction, external package, random number generation, or actual query implementation at scale. Small exhaustive submodular tables test the literal block certificate inequalities and mixed threshold expectation identities. A simple finite rational mixture with uniform and endpoint subsets is used only as a control for the abstract replacement lemma; it is deliberately not the small-support family. Larger dyadic checks verify the finite-difference and integrated lower ledger on separate explicit small functions. Run `bash replay.sh` to reproduce `verified.json` byte-for-byte, and `sha256sum -c SHA256SUMS` for file integrity. Numerical checks corroborate the proof but do not replace the analytic all-n argument. No claim of independence from the named public universal-support theorem, no actual hardware benchmark, no optimal deterministic ratio claim.

## Independent reproduction and scope note

The original manifest was checked and an independent default Python replay reproduced the recorded evidence byte-for-byte, with 1,052,048 exact controls. These finite checks supplement the proof. The precise novelty is a deterministic fixed-family, one-batch value-query bound with potentially unqueried output, conditional on the cited universal-family theorem. This is not a uniform polynomial computation of that family, an improvement to the queried-output lower ceiling, or a resolution of the optimal randomized or deterministic ratio. Hajiaghayi's [Fully Dynamic Unconstrained Submodular Maximization, arXiv:2610.38865](https://arxiv.org/abs/2610.38865) also analyzes the same positive-chain certificate in a randomized dynamic setting and states its sqrt(2)-1 tightness; no novelty is claimed for that certificate itself.
