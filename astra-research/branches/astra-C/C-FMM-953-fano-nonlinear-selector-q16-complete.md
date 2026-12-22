# C953 — Exact four-bit obstruction for nonlinear Fano-role banks

**Finite, exhaustive result.** Let (G=mathbb F_2^4). For every family of linear maps (h_t:mathbb F_2^3	o G), with completely arbitrary (possibly nonlinear) dependence on (tin G), let
[
 S_lambda={t+h_t(lambda):tin G},qquad lambdainmathbb F_2^3setminus{0}.
]
Then (prod_{lambda
e0}|S_lambda|ge16^3=4096). The bound is attained by (h_t(lambda)=lambda_1t): four nonzero roles are constant and the other three each have image (G). The witness is not required to have (h_t) injective; the lower also holds if injectivity is imposed. C942 established the analogous 3-bit obstruction using a separate implementation; its first SAT attempt at 4 bits was inconclusive. This exhaustive specialized decision now completes that finite case. No claim for q32, larger dimensions, larger role spaces, or arbitrary subsets of G instead of all t.

## Normalizations and finite cover

Subtract (h_0(lambda)) from all (h_t(lambda)). This independently translates each role set without changing sizes and arranges (0in S_lambda) for all roles. If one role (lambda
e0) is a singleton, it is now zero. Each of the three pairs ({mu,mu+lambda}) of the six other roles satisfies ((t+h_t(mu))+(t+h_t(mu+lambda))=t). Hence its two support sizes have product at least 16, proving the bound. Otherwise all sizes are at least 2. On each Fano triple ({a,b,a+b}), summing the three values gives t, so the three support sizes have product at least 16.

In `fmm_C953_fano_q16_profiles.py`, enumerate all seven support-size vectors in [2,16] with strict product <4096 and the seven necessary Fano-triple inequalities. Quotient by the full 168 element (mathrm{GL}_3(mathbb F_2)) action on nonzero roles (construct it by choosing an ordered basis). Exactly 138 profiles remain. Choose a basis of roles minimizing the product of its three cap sizes; relabel those roles to 1,2,4. The enumeration guarantees each of their size caps is 2 or 3. Other role choices are not constrained beyond their sizes.

Choose their three support sets (X,Y,Z) containing 0, with actual sizes equal to their cap. It suffices to do this even if solution sets are allowed smaller: extra unused elements may be added before the search. There are at most six nonzero elements to specify in these sets. Scan those elements in a fixed order, requiring each to be either nonzero in the span of earlier choices or the next standard unit. This is a complete (mathrm{GL}_4(mathbb F_2)) normalization of the initial independent flags; it does not presume they span four dimensions. Repeated elements within the same support are disallowed. Sorted supports and the mask key eliminate duplicate orderings without eliminating any orbit. Since the identities are XOR and every t is tested, the same coordinate basis permutation applies to all remaining roles.

For each of 15 nonzero t and each (xin X,yin Y,zin Z), the four remaining role values are exactly
[
 (Z_3,Z_5,Z_6,Z_7)=(t+x+y,t+x+z,t+y+z,x+y+z).
]
Choose one such tuple per t; the only evolving constraints are four support masks starting with element 0 and their respective caps. C++ DFS chooses an unassigned t with fewest currently compatible tuples, tries all those tuples, and discards mask states breaching a cap. A mask-profile succeeds exactly when the collection is covered. No floating bound, time cutoff, heuristic branch deletion, or unverified SAT oracle enters the negative result.

## Reproduce

From this branch:
```sh
python3 fmm_C953_fano_q16_profiles.py > C-FMM-953-fano-q16-profile-input.txt
clang++ -O3 -std=c++17 fmm_C953_fano_q16_exact.cpp -o c953_fano_q16_scout
./c953_fano_q16_scout < C-FMM-953-fano-q16-profile-input.txt > C-FMM-953-fano-q16-scout.log
clang++ -O3 -std=c++17 -DNO_MEMO fmm_C953_fano_q16_exact.cpp -o c953_fano_q16_nomemo
./c953_fano_q16_nomemo < C-FMM-953-fano-q16-profile-input.txt > C-FMM-953-fano-q16-nomemo.log
```
Both variants close all 138 profiles, 6,753 ordered normalized settings, with 12,877,608 / 24,049,976 DFS nodes respectively. The second explicitly disables all state memoization. The generator and elementary finite covering argument are the certificate; the logs provide replay counts rather than just a returned Boolean. The nominal profiled order uses rank-normalized role support sets, not the previously inconclusive SAT encoding.

The finite threshold is the linear-simplex support-product exponent 3. It tests a possible route to beating the (1/2) binary outer routing density exponent by a fixed small nonlinear selector. It does not by itself prove a nonlinear asymptotic ceiling: higher-dimensional labels can mix their coordinates and need not decompose into four-bit blocks.
