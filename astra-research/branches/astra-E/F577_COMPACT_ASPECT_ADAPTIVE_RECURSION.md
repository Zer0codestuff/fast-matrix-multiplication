# F577. Compact control families with aspect-dependent recursive shape ratios

Extension of F574 using the same joint lower block and upper comparison, but action menus can be infinite compact families and displacement vectors can vary with normalized aspect. This is a theorem for exact paid stencils with verified assumptions; changing the evaluated shapes does not itself produce a new exact stencil.

## 1. Replacement of the finite lemma

Let F(w)_s be the minimum over a compact row family of nonnegative row weights, continuous on that family. Suppose no w>0 has F(w)>w. For delta>0 put G=e^(−delta)F and iterate x^0=0, x^(k+1)=1+G(x^k). This sequence increases. If all coordinates diverged, take k with min_s x^k_s≥C and e^delta(1−1/C)>1. Then
```
F(x^k)=e^delta(x^(k+1)−1) ≥ e^delta(x^k−1) > x^k,
```
a contradiction. This is a simpler replacement for the recession argument even in finite F574, and it does not rely on the constraints being polyhedral.

On the nonempty set B of coordinates with finite limit, select minimizing rows along a convergent subsequence for each s∈B. A positive coefficient on any divergent coordinate is impossible in the limit because the selected sum stays bounded. Hence the limit row is supported on B; its evaluation on the limit vector x*_B is at most x*_s−1 after scaling by e^(−delta) (contributions from vanishing weights times divergent coordinates can only be nonnegative and may be discarded here). Consequently rho(M_B)<e^delta. Along delta↓0 take one repeated B and convergent subsequences of the compact row choices, and use continuity of spectral radius and exact structural zeros. This yields rho≤1. Exclusivity with F(w)>w is unchanged. The proof does not assume unique optimal rows or a common eigenvector.

## 2. Conditions for compact/slowly varying exact actions

For each phase let its available continuing controls be a finite union of compact parameter sets, each with a fixed finite labelled list of relevant child phase destinations. For an action parameter a and normalized point x, let d_e(x,a) be jointly continuous, uniformly bounded, and locally Lipschitz in x uniformly in a in the interior. Let optional paid external floors b_a(x) be jointly continuous (absence of these children a distinct fixed pattern), and stop g_s(x) continuous. At a positive interior shape, actual available exact actions may be a mesh of this compact family, provided each parameter can be approximated there along the lattice sequences in a joint locally uniform manner and actual actions have no extra limit options. Edge ratios and external log prices must satisfy the same locally uniform consistency on actual actions. Maintain a uniform Lyapunov margin as in F574 or F575, valid for all controls and relevant x, so finite recursion and cutoff boundary bounds are justified. If logs are normalized by a root parameter, the integer-rule families may depend on that parameter; homogeneity requires the geometric data to be homogeneous of the proper degrees (e.g. ratios depending on log proportions), or the underlying exact recurrence independent of the normalization.

Then F574's conclusions and joint tests remain valid with compact controls, evaluating the discount weights using d_e(x,a) at the contact point. At strict tests upper actions can be approximated within the actual mesh; lower optimizing actions converge along a subsequence by compactness, so admissibility and ratio estimates pass to the limit. The strict J+ families need not be compact; upper tests quantify over chosen policies only. J− families are closed within each compact action pattern (for a fixed contact z), so the lemma applies.

## 3. Comparison with different local ratios

At a doubled gap, p=(x−y)/eta and the slope perturbation adds c q, c≥eps. Standard doubling compactness gives more than x−y→0: also ||x−y||²/eta→0. Indeed the penalized maximum is at least the maximum on the diagonal in every eta, and semicontinuity bounds any subsequential unpenalized limit by that diagonal maximum. Thus uniformly in the chosen controls
```
|p·(d_e(x,a)−d_e(y,a))| ≤ L_d ||x−y||²/eta = o(1).
```
The index/label support does not change. The lower block policy is permitted at x after comparing b_a(x) vs b_a(y) uniformly in a and removing all children outside the tie class as in F574. With the optional similarity D_ss=exp(−c lambda_s), its upper matrix is at most exp(o(1)−c sigma) times the lower matrix termwise. This is strictly subcritical for small eta, proving comparison and thus limits. If d_e is merely continuous and not known to be Lipschitz, do not claim this comparison for arbitrary profiles (slopes p can grow); a separate uniform slope bound like F576 may allow replacing Lipschitz by continuity in a narrower class.

## 4. Physical shape-adaptive fixture (no advantage claim)

At shape n compute u_i=bit_length(n_i) and exact rational
```
q(n)=2−u1/[25(u1+u2+u3)],  child_i=ceil(n_i/q(n)).
```
Each child dimension is at least ceil(n_i/2), so ordinary Strassen's seven products are exact after zero padding. A single phase may continue via this padded stencil or stop classically, until fixed thin cutoff. On normalized interior x, log(q(n)) uniformly tends to ell(x)=log(2−x1/[25 S(x)]). This is continuous, locally Lipschitz and uniformly ≥log(49/25)>0; the model is genuinely shape adaptive but deliberately worse than plain Strassen on squares.

The full exponent is separately computable. All seven branches have the same shape. Above any fixed positive normalized thin margin, along the potential displacement t each coordinate has lost the same t+o(1), so the scaled number of steps tends to the separated-variables integral of 1/ell(x−t·1). This is the Euler/Riemann limit along the single shrinking profile, using uniform ratio convergence and positive lower ell. The case q(n) rational and ceil errors is included: local steps differ by o(1/L) and the residual number of steps after first reaching a small normalized margin is O(margin*L) since each coordinate loses a uniformly positive log amount above the fixed thin cutoff. Stopping at t∈[0,m], m=min x, would cost
```
S(x)−3t + log(7) integral_0^t [1/ell(x−r·1)] dr.
```
Its derivative is strictly negative wherever defined, because (49/25)^3>7. Thus the exact exponent is the above expression at m. Equal-coordinate x uses constant ell along the path and its square exponent is log(7)/log(2−1/75). For unequal coordinates the integral generally varies with the shape along the path. At a cube the direction at t=m is assigned its constant limiting ell. No floor term gets dropped and no branch shares costs.

Run `F577_verify_aspect_adaptive.py`: it reruns the exact Strassen coefficient certificate, computes the optimum paid cost for integer sizes at several scales with arbitrary-precision integers and exact rational padding, and reports convergence toward numerical quadrature for 3 rays. Quadrature numbers are descriptive, not the proof.
