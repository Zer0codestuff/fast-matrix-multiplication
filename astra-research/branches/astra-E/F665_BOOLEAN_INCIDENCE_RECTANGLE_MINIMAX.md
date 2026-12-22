# F665. Boolean incidence multiplication: an oracle-robust adaptive box separation

Status: proof and exact seven-box replay below; literature priority open. This is an upper-bound/comparator result for naturally masked matrix multiplication, not a bound for unmasked square MM. It neither claims to beat all existing algorithms on this mask nor claims a new value of the ordinary MM exponent.

## 1. Target and comparison class

Let T_m be the incidence-algebra multiplication of the Boolean lattice on m bits:
C_{i,j}=Σ_{i⊆k⊆j} A_{i,k} B_{k,j}.
A,B are arbitrary on comparable pairs. In a bit its chain triples (i,k,j) are 000,001,011,111. The mask is exactly the m-fold product of this language; matrices have side N=2^m. This is NOT subset convolution with inputs depending only on the difference of endpoints.

A d-bit action partitions all 4^d chain triples of an unprocessed block into full physical boxes I×K×J. On each child box append its three widths |I|,|K|,|J| by multiplication to the inherited widths. The subsequent action can depend on the entire history. At the end, pay independently for an unrestricted dense multiplication on each resulting box; add the resulting outputs. There is no sharing of multiplications between boxes. Distinct actions may choose different common unprocessed original positions, which changes nothing because the remaining language is a direct power. Rows, inner labels, and columns in each block can be arbitrarily chosen, not necessarily intervals. Only the comparison uses fixed maximum primitive block size; it does not restrict correctness of possible algorithms outside this model.

## 2. Optimal dense rectangular leaf oracle, all fields

Fix a field F. Define
g(x)=lim_n log_2 R_F(M_{2^ceil(nx_I),2^ceil(nx_K),2^ceil(nx_J)})/n
for x≥0. Ceil, padding and Kronecker submultiplicativity give the limit by Fekete; subadditivity in x follows by padding the product of the two rounded sizes. Positive homogeneity follows first on positive rationals by subsequences, then on reals by the Lipschitz bound below. Consequently g is convex. Monotonicity and the disjoint-tiling bound give 0≤g(x+h)−g(x)≤Σ h_i for h≥0 (dyadic sizes divide), hence continuity and subgradients in [0,1]^3 in the open orthant. Homogeneity makes a supporting gradient v obey g(x)=v·x at its point of support; continuity extends the supremum to the boundary. It follows that
g(x)−Σ x_i = max_{u∈Q} −u·x,
Q={u∈[0,1]^3 : g(x)≥Σ x_i−u·x for every x≥0}.
This is nonempty compact convex. The three e_i belong by ordinary flattenings. And 0 not in Q, since Strassen gives g(1,1,1)≤log_2 7<3, over every field.

For any actual dimensions a,b,c (including 3), R_F(M_{a,b,c}) ≥ 2^{g(log_2(a,b,c))}: tensor power then round each coordinate up to the nearest power of 2; tiling gives ≤8 times the powered rank and the limit proves the assertion. Conversely, for any ε>0 there are algorithms of arithmetic cost ≤C_ε poly(1+S) 2^{g(x)+εS} uniformly for x=log_2(a,b,c), S=Σx. To see the uniformity, cover the normalized simplex by a finite grid of componentwise upper directions with sum excess <ε/4; pick in each direction one fixed dyadic seed near its rank limit, repeat that seed until it covers x, then pad. Relative seed rounding and finite startup cost can be absorbed in εS and C_ε. Increasing seed power if necessary allows the total rounding excess <ε/4. The seed tensor's linear transforms on Kronecker powers cost O(k r^k) by separable sweeps, since each factor dimension is at most seed rank r. This converts the rank-oracle construction to an arithmetic algorithm with the same exponent. Output addition/routing per dense box is at most proportional (up to poly(m)) to its dense output size, which is already bounded by flattening rank.

## 3. Exact adaptive minimax (any finite menu, constant d)

For each action p and full box B put Δ_B=(log_2 |I_B|,log_2 |K_B|,log_2 |J_B|). Under a uniformly random chain of d bits, B has probability |B|/4^d. Let L=4^d, f_p(u)=E_p[2^(−u·Δ)] and
r=max_{u∈Q} min_p f_p(u).
For h blocks with choices based on history let X be the sum of child increments. The normalized oracle cost of the full partition, divided by L^h, is exactly E[2^{g(X)−ΣX}]. For a fixed u, E[2^(−u·X)]≥(min_p f_p(u))^h by conditional expectations; hence every policy costs at least L^h r^h in the dense leaf oracle.

For the converse, first take a finite ε-net u_1,…,u_M of Q in ℓ∞, and use
V(X)=(Σ_j 2^(−u_j·X/p))^p, p>0.
Then the oracle penalty ≤2^{ε ΣX} V(X), and V(0)=M^p. Choose the next action minimizing f at ū=Σ_j w_j u_j ∈ Q, where w_j is the normalized simplex of the terms in that sum. Uniformly in w and the finite bounded list of increments,
  V(X+Δ)/V(X) = (Σ_j w_j 2^(−u_j·Δ/p))^p
                        = (1+O(1/p)) 2^(−ū·Δ).
This is Taylor on a fixed bounded interval (or Hoeffding), with constant independent of X, h, M, and p≥1. Thus E[V(X_h)]≤M^p((1+O(1/p)) r)^h. Taking p→∞ and ε→0 after the growth rate gives upper bound Lr, matching lower. For each fixed desired error one can choose rational approximate net vectors and approximate f to fixed P bits with strict slack, computing actions from dimensions with polynomial-in-m overhead; alternatively group coordinates into finite packets, optimize a finite decision tree once at that horizon, and tensor it. The finite packet option alone avoids any assumption of an efficient real oracle for Q or exact comparison of transcendental action scores. Notice that arithmetic per scalar-routing index as well as additions between independent leaf outputs is covered by the same growth bound.

We use only factor masses and actual exponents. This is not a finite-state support-automaton/Perron result: X is accumulating unbounded logarithmic physical widths and the objective is the true dense rectangular exponent rather than scalar leaf count. A single fixed square blocking price is also handled by replacing Q by the convex hull of (3−ω)e_i; this price need not be tight for actual rectangles.

## 4. Every 1-bit partition vs seven physical 2-bit boxes, robust to the exact oracle

The only nonsingleton boxes among one-bit chains are the adjacent pairs: J free on {000,001}, K free on {001,011}, I free on {011,111}. Thus by coalescing any disjoint adjacent unused singletons, the only nondominated actions are P0=(J-pair,I-pair) and P1=(000 singleton, K-pair,111 singleton). For x=2^(−u_I), y=2^(−u_K), z=2^(−u_J), their normalized prices are (x+z)/2 and (1+y)/2. Let r_1 be the maximum on Q of their minimum.

At every maximizer the two prices agree. If the first is strictly smaller, move slightly toward e_K in Q. The first increases strictly, since at least one of u_I,u_J is positive (if both 0, first=1 cannot be strictly smaller), and stays smaller by continuity. If the second is smaller, move toward e_I; u_K>0 by the same argument. Thus x+z=1+y. At such a maximizer at least one of x,z is strictly between 1/2 and 1: the only alternatives are (1/2,1) or its mirror (y=1/2, price=3/4), or (1,1) requiring u=0. Both 1/2 is impossible. The 3/4 alternative is not maximal, since (e_I+e_K)/2 is in Q and gives (1+1/√2)/2>3/4.

Now take these seven full boxes in two bits (native bitmask labels 0,1,2,3):
  {0} × {0}       × {0}
  {0} × {0,1}     × {1}
  {0} × {0,2}     × {2}
  {0} × {0,1,2,3} × {3}
  {1} × {1}       × {1,3}
  {1,2,3} × {3}   × {3}
  {2} × {2}       × {2,3}.
They partition all 16 chains, checked by exact direct replay. Their unnormalized dense moment is 1+4y+4y²+4z+3^(1−u_I). At equal P0,P1 the 2-step one-bit reference price is 4(1+y)^2. The difference is
  1+3^(1−u_I)−2·2^(1−u_I),
strictly negative for 0<u_I<1 by strict concavity of t↦t^(1−u_I), applying midpoint concavity at t=1,3. Complementing the Boolean indices and exchanging I,J yields the mirror box partition, covering 0<u_J<1. The 2-bit menu also contains two repeated copies of either P0 or P1, so it is nowhere worse than the squared 1-bit pointwise optimum. At every old maximizer a new box partition is strictly better. Continuity and compactness make the new 2-bit worst rate strictly less than r_1². By §3 this proves a strict exponential advantage over ALL adaptive 1-bit full-box policies even using the same actual optimal MM rectangular asymptotic rank oracle, without knowing g or ω numerically. It is not a claim against algorithms allowing inter-box cancellation, coupled dispatch, larger partition blocks, or arbitrary other factorizations.

## 5. Strong global falsification of the first narrow BCLR upper

F663 separately gives an exact integral-coefficient polynomial degeneration of the 4×4 diamond incidence support with 14 terms. Its Kronecker powers yield exact computation of side 4^m by extracting coefficient ε^m from 14^m terms whose three polynomial factors have degree at most m. There are binom(m+2,2) triples of degrees summing to m; available univariate polynomial tensor-factor sweeps finish in O(poly(m)·14^m) operations. F664 proves no two-layer separately paid border stencil using any first-tier binary pairing of physical labels on three axes can get 14: 21 partitions cost ≥16, six cost ≥15 by modular Koszul lower bounds / Strassen commutator. For arbitrary common physical digit peeling, summing the native chain-count potential across suffix triples gives ≥4^m local scalar leaves since any subset of the four physical chains has border rank exactly support. For 4 terms use noncommutativity of the identity-containing left-regular 3×3 slice space; at ≤3 the leg whose repeated pair was omitted has independent terms. These lower bounds are NOT lower bounds on dense grouped volume.

In fact F663's rate √14 per original bit is already dominated by a straightforward full rectangular partition. Use P0 in half of the coordinates and P1 in half. With square blocking γ=2^(ω+ε−3), pay at most const ×2^(i+k+j) γ^min(i,k,j) on each dyadic box. Use γ^min≤γ^i+γ^k+γ^j; summing locally gives rate ≤√(8+8γ) per bit. One-bit adaptive policies optimized against this same price attain 2(1+√γ) (§3, simplex Q scaled by 3−ω−ε, maximum at (.5,.5,0) or (0,.5,.5) after rescaling). The seven-box adaptation beats even that per §4. In particular NO global novelty claim is made for the 14 upper.

## 6. Related primary sources and scope

- Boyer and Dumas, primary poster with standard BCLR degenerating polynomials (exact F663 uses its two-row restriction): https://membres-ljk.imag.fr/Jean-Guillaume.Dumas/Publications/p14_BoDu.pdf .
- Conner, Gesmundo, Landsberg, Ventura, https://arxiv.org/html/1909.04785 §5.2: T4 support consists of 113,122,212,231,321; remove 212 and order 113→122→321→231 to get our four-chain noncommutative tensor up to basis permutations. Scale a2 by t and b3 by t^−1 to delete 212 while preserving other terms. Their square upper entry 14 is expressly numerical (residual 0.0144842), so it is not an exact prior witness. T3 also contains a permuted support after deleting one term. We do not assert priority; classical mask/poset multiplication or unreported methods may be stronger.
- For a conservative concrete square price use Dupont et al. https://arxiv.org/abs/2608.16884 (ω<2.371177) on fields in its applicable model. The same-oracle strict separation needs only rank 7 for 2×2 square multiplication and works over every field.
- Sparse matrix multiplication and usual subset convolution have different input promises or complexity measures: the claim is on independent full interval-entry incidence tensors.
