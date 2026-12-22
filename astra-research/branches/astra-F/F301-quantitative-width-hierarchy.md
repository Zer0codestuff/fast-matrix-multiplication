# F301 — Quantitative minimum state width for near-optimal positive orientation pressure

**Results.** Fix a constant normalized weight cap \(C_0\ge1\) at each requested depth \(L\), without requiring the controllers for different \(L\)'s to agree.

- For the actual D791 rank-seven gauge and the exact globally optimal gauge of F300, any controller attaining weight \(\le C_0 m^L\) must have peak width \(\Omega(\log\log L)\). This holds for arbitrary time dependence. F298 gives a single polynomial-width schedule with a seed-dependent constant cap. The lower is conservative, not a sharp characterization.
- For the explicit, intentionally redundant, rank-17 fixed ordinary \(2\times2\) seed of F294, the necessary width is \(L^{\Omega(1)}\) under the same restriction, again with time dependence allowed. Since F298 also gives \(L^{O(1)}\) width for one constant cap, there is a genuine polynomial state-size regime in this fixed-seed model. No polynomial lower is claimed for useful Strassen gauges from this argument.

The object being counted is controller states within a layer (possibly relabelled in the next layer), not recursion depth, algebraic rank, number of products, or bit space of an arbitrary adaptive program.

## 1. Faster window bounds for the local valuation obstruction

In the assumptions of F296 §§1–3, allow all normalized atoms to have any fixed valuation lower \(\kappa>0\). Retain its field degree \(n\), denominator \(D\) and archimedean height \(H\). The powers of the positive contraction give \(v_p(v_w)\ge\kappa |w|\) coordinatewise. We replace the crude recurrence's use of the same maximal length on every pivot row.

Among the column vectors \(v_w\) of a finite window, greedily take an independent basis ordered by **earliest word length**, including \(v_{\varnothing}={\bf1}\) first. Write lengths \(\ell_1=0\le\ell_2\le\cdots\), with missing lengths set to infinity. For the first \(s\) independent rows, the original scaling by \(D^{\ell_i}\) gives a nonzero pivot determinant \(\Delta\) with all conjugates bounded in modulus by \(s!H^{U_s}\), where \(U_s=\sum_{i=1}^s\ell_i\). Thus
\[
 v_p(\Delta)\le n\big(\log_2(s!)+U_s\log_2 H\big).
\]
Choose the integer
\[
 T_s=1+\left\lceil
   \frac{n(\log_2(s!)+U_s\log_2 H)}{\kappa}
   \right\rceil
\]
using an integer upper bound in place of its expression if desired. Increase \(H\) if needed so \(T_s>\ell_s\). If \(\ell_{s+1}>T_s\), then every column of length \(T_s\) is in this span, so F296's Cramer vector evaluates it with strictly positive valuation. A uniform output law would instead evaluate it to one, and §3 of F296 converts this discrepancy to a positive total variation lower. If this gap has not yet occurred then \(\ell_{s+1}\le T_s\), giving
\[
 U_{s+1}\le (1+n\log_2 H/\kappa)U_s+2+(n/\kappa)\log_2(s!).
\]
With \(U_1=0\) the resulting bounds on \(U_s\) and \(T_s\) are at most \(c_1\gamma^s\) for fixed seed-dependent constants \(c_1,\gamma>1\), by summing the geometric recurrence (e.g. \(\log_2(s!)\le s^2\)). Since there are at most \(q\) pivots, a gap is encountered within \(K_q\le \lceil c_2\gamma^q\rceil\) output length for a width-\(q\) machine. This reasoning applies to each separate finite window, including repeated pivot lengths or jumps by more than one rank in a layer.

Apply the F296 discrepancy argument at its selected gap, or upper bound its determinants by the original coarse \(G_q=(q+1)q! H^{(q+1)K_q}\). Each window then has a relative entropy deficit at least \(d^{-2K_q}G_q^{-2n}/2\) uniformly over all real initial state distributions. So \(\log(1/\epsilon_q)=O(qK_q+q\log q)\le c_3\gamma_1^q\) for a fixed enlarged \(\gamma_1>1\). If the normalized worst mass at depth \(L\) is at most \(C_0\), entropy subadditivity over those windows gives
\[
  \lfloor L/K_q\rfloor\epsilon_q\le\log C_0,\qquad
  L\le K_q(1+\log C_0/\epsilon_q).
\]
In particular \(\log\log L\le q\log\gamma_1+O(1)\), giving the asserted lower. The initial state is arbitrary and can be reselected at each depth. F295 has \(\kappa=1\); the minimizing F300 embedding has \(\kappa=2/3\), both with a fixed number field and heights.

## 2. A stronger state lower for the separable physical seed

For any separable table \(a[x,t]=s_x\pi_t\) as in F294 let \(\delta=\log d-H(\pi)>0\) and \(\Lambda=\|C^{-1}\|_{1\to1}\), for its invertible orientation channel \(C\). In **every** finite length-\(k\) window of width \(q\), even if migrations and orientations vary at each step, the hidden orientation word is a deterministic function of the initial state and \(k-1\) independent product draws of law \(\pi\). Thus its entropy is at most \(\log q+(k-1)H(\pi)\). The emitted output block is the same memoryless channel tensor applied to that orientation block: conditional emission noise is independent of the product draws because separability factors the joint edge weight. This reasoning requires no stationary state distribution at any depth.

Apply the entropy and inverse-channel inequalities of F294 with \(k=\lceil4(\log q+\log2)/\delta\rceil\). For every block the entropy deficit is at least \(\delta^2\Lambda^{-2k}/(2\log^2d)\ge c(q+1)^{-\beta}\), with \(\beta=8\log\Lambda/\delta\) and a positive seed-dependent \(c\). Combining \(k=O(1+\log q)\) with the same window count gives
\[
 L\le C_2(1+\log q)(q+1)^\beta ,
\]
where \(C_2\) also depends on the prescribed prefactor cap. For the physical seed of F294 one can use \(\delta\ge7/32,\ \Lambda=29/2\), along with \(\rho=B/m<.66\); the upper from F298 applies. This proves an explicit positive polynomial lower exponent, without transferring it to nonseparable formulas.

## Verification notes

These are analytic corollaries of exact local and channel certificates already replayed in F294–F300. The pivot recursion uses each individual row length once in its determinant height, not the largest length for all rows. The entropy window law is unconditional in each block, so nonstationary changes of the controller within a block or between blocks do not change the argument. No prior complexity lower for arbitrary FMM is asserted. No publication.
