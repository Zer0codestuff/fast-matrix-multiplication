# F575. Cycle-weighted shape Lyapunov condition, and unshared-exit counterexample

F574 assumes strictly decreased log-volume at each recursive edge. Its conclusion actually holds if some positive linear form q on the log-shape coordinates has strictly positive cumulative decrease around every directed cycle of the finite phase graph. This includes templates where an exact paid child on an individual edge is *larger* by the raw volume metric. It is an extension of F574's model, subject to the same exact paid and uniform rounding assumptions. F574 review pending.

## 1. Finite cycle criterion and proof delta

There is such a q iff the following finite linear system is feasible (for real log ratios):
```
q_i ≥ 1  for each shape coordinate
q·d_e + lambda_s - lambda_t ≥ 1  for every recursive edge e:s→t
```
For a fixed positive q, cycle sums >0 permit rescaling q so all simple cycle sums exceed their lengths. Then the difference constraints lambda_t−lambda_s≤q·d_e−1 have no negative directed cycle; take shortest path potentials from an auxiliary zero-linked source. Conversely sum around each simple cycle; the phase potential telescopes. If the phase graph is a DAG this check is automatic. This criterion does not require the signed raw log-volume decrease to be positive on each edge. If no such q exists, there is no claim of termination or convergence here.

Use q·log n+lambda_s as Lyapunov potential. With a fixed large cutoff the uniform padding errors eat at most half the 1 margin. This proves termination and depth O(log volume) exactly as the original case. The F574 §2 test rules are unchanged at the designated slopes, since physical d_e still determines weights. In F574 §3, instead perturb u_s downward by eps*(Q+1/(R−Q)), Q=q·x. Its contours bound the positive shape orthant because each q_i>0. All edge identification arguments are unchanged and upper slope p+c q, c≥eps. Let D_ss=exp(−c lambda_s). For the selected closed block B,
```
[D M_B(p+c q) D^{-1}]_{s,t}
 = sum_{e:s→t} exp(−p·d_e)*exp(−c*(q·d_e+lambda_s−lambda_t))
 ≤ exp(−c) M_B(p)_{s,t}.
```
Similarity preserves rho, so the strict upper contradiction survives. Bounds f and S and face squeeze are unaltered.

If paid children also permute shape axes, add a finite orientation label to each phase, using one of the six coordinate permutations to re-express all child shapes in the root-axis convention. Fixed orientation actions become ordinary translations on this expanded finite graph. Run the same LP there, assuming local uniform padding errors in all labelled cases. The MM face and classical bounds are permutation invariant. This covers any finite orthant-preserving coordinate symmetry group with invariant boundary bounds, not arbitrary linear transforms.

## 2. Concrete ordinary-MM test: replacing distinct stops by their minimum is false

A/B each computes exactly the same ordinary square product. Dyadic half templates suffice. 
- A has classical stop cost n³; its single recursive action has 9 slots labelled 8 A,1 B. Obtain an exact 9-term stencil by splitting one classical product into two equal half-weight terms over Q (no zero terms).
- B also has the classical stop, but has the additional option to run the pure Strassen algorithm to scalars at cost 7^d when n=2^d. Its single recursive action has 7 Strassen slots labelled 1 A,6 B.
- Starting at scalar base 1, exact optimal costs are A_d=8^d and B_d=7^d by induction. A’s continuation costs 8·8^(d−1)+7^(d−1)>8^d; B’s costs 8^(d−1)+6·7^(d−1)≥7^d. For all integer n the same exponents follow by fixed power-of-two upward recursion/padding, or induction on bounded upward rounded halves with standard constant factors. In phase B the available Strassen stopping exponent away from square shapes is S−(3−log2(7))*min x; this comes by repeating the seven equally padded halvings until min side is constant, and is continuous on the orthant. The profile of the model on the square remains split.
- The **continuing** graph is robustly irreducible even though cheap stop only available in B. If one falsely makes this stop available also in A, induction gives both phases exponent log2(7), so the scope of F573 is real. F574 handles the unshared stop without a common exponent. This is a falsification fixture, not a practical MM improvement.

`F575_verify_unshared_exit.py` independently checks 64 coefficients of each exact variable stencil and compares both models up to depth 26. The synthetic integer half-weight itself is Q-only; no rank claim outside Q. This test is intentionally unlike the trap in F573, where the continuing graph itself violates robust recurrence.
