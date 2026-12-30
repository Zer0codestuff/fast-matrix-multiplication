# No bounded number of exact value-oracle rounds attains one half for unconstrained submodular maximization

Research theorem candidate, December 30, 2026. Stronger bounded-degree integer-range successor to the preserved binary-quantitative proof (manifest af45ea2bade13c2a7ac51a3f89d34e0a7f7c48a001845facf7316e211ab517c1) and original larger-branch proof (manifest f86759f84df802900d14c8a89c699ac955fc39f9a8c05fa9393cf9655414549d). Pure abstract set-function value-oracle complexity, not a practical implementation or hardware result. All queries and the returned set may be arbitrary subsets; the upper bound on the number of rounds is worst-case. The oracle can have exact nonnegative integer answers of logarithmic bit length, even in the growing-round lower bound below. In addition to a strict gap for every finite number of rounds, the construction gives a quantitative almost-logarithmic lower bound in inverse accuracy (not a polynomial lower bound).

## 1. Main statement and prior-art gate

**Theorem.** For every integer `r>=1` there exist constants `a_r,c_r>0`, an integer `D_r`, and, for all sufficiently large multiples `N` of `D_r`, a distribution over nonnegative submodular functions on `[N]` with integer values bounded by a fixed polynomial in N (constant prefactor depending on r), such that every randomized `r`-round value-oracle algorithm making at most `exp(a_r N)` queries in total has expected approximation ratio at most `1/2-c_r` on some function in the support. The returned set need not have been queried. The functions can be normalized to have `f(empty)=f([N])=0`. Explicitly one can take

```
c_r >= 1 / [512 (32 r 2^r (1+384r^3)^(r-1))^2]
    = exp(-O(r log(2r))).
```

Consequently no bounded number of adaptive rounds independent of `N` attains a uniform exact `1/2` expected approximation with polynomially many queries, or even a `1/2-o_N(1)` guarantee. Quantifying a bounded-degree simultaneous exact mask, a uniform exact-half, polynomial-query algorithm must in fact use `Omega(log log N / log log log N)` rounds for all sufficiently large N even on nonnegative integer functions with all values at most `N^63` (Section 6). Moreover the number of rounds needed for a uniform `1/2-epsilon` guarantee with polynomial query complexity, when the number of rounds is independent of N, is at least `Omega(log(1/epsilon)/log log(1/epsilon))` as epsilon tends to zero. Indeed any such r-round guarantee requires epsilon>=c_r, hence `log(1/epsilon)<=O(r log(2r))`. This concerns uniform worst-case guarantees at each fixed epsilon. Section 6 separately gives the stated, more limited growing-r bound in N. Combined with the classical constant-in-N approximation scheme for every fixed positive epsilon, this separates approaching the optimal approximation factor from attaining it in bounded adaptivity.

Direct primary comparators checked December 30, 2026:

* Graur--Gupta--Pittu--Svensson, [Non-Adaptive Submodular Function Maximization](https://arxiv.org/abs/2612.43047), December 26, 2026, [current author's PDF revision](https://borowiecki.dev/pdf/2612.43047), Section 1.1 and Section 1.3. The original paper gives one-round upper hardness `0.4955` and randomized algorithm `sqrt(2)-1`; the revised introduction reports an exact optimal randomized one-round factor `2(sqrt(39)-6)` using Astra 6.3 and Lean. The original mask lemma (Lemma 4.5 in the current PDF) and the layered information idea motivate our completely independent nested construction. The present theorem does not improve the one-round constant and applies to all fixed numbers of rounds. Their Section 1.3 cites approximations below half with constant adaptivity and a conditional improvement above half on certain inputs.
* Chen--Feldman--Karbasi, [Unconstrained Submodular Maximization with Constant Adaptive Complexity](https://arxiv.org/abs/1811.06603), Theorem 1.1 and Appendix Theorem A.1: for every fixed positive epsilon a `1/2-epsilon` approximation with nearly linear query complexity in `~O(1/epsilon)` rounds. The question in their introduction and theorem use an approximation with a positive epsilon; they do not supply a literal exact half at bounded rounds. Ene--Nguyen's 2018 related result likewise targets positive epsilon, as cited in the Dec26 paper.
* Li--Liu--Vondrak, [A Polynomial Lower Bound on Adaptive Complexity of Submodular Maximization](https://arxiv.org/abs/2002.09130), STOC 2020, Theorem 2.1: lower bounds polynomial in the accuracy parameter for monotone cardinality-constrained maximization; Section 4, Theorem 4.1, gives a different result for unconstrained maximization: if a uniform random subset is bounded away from half the optimum, then a strictly above-half guarantee is possible on those instances in O(1/delta^2) rounds (gain Omega(delta^2) for random-set deficit delta). Our deficit depends on the prescribed r and can go to zero with r, so there is no contradiction; we assert no general polynomial-in-1/epsilon lower bound. The monotone constrained lower bound does not imply the theorem here.
* Feige--Mirrokni--Vondrak, [Maximizing Non-Monotone Submodular Functions](https://doi.org/10.1137/090779346), SIAM J. Comput. 40(4), 2011: the general polynomial-query approximation threshold is half. The exact-half algorithm of Buchbinder--Feldman--Naor--Schwartz uses adaptive sequential decisions ([SIAM J. Comput. 44(5), 2015](https://doi.org/10.1137/130929205)). Vondrak's [symmetry-gap framework](https://doi.org/10.1137/110832318) is the antecedent of the hiding/refinement argument. Neither general half hardness nor symmetry alone prohibits an exact half guarantee at a bounded number of batches.

Our direct searches of the recent arXiv literature, GitHub, and the Dec26 source (including its current revision and related-work section) found no equal-scope all-finite-round strictly-sub-half result. The algebraic skew-extension construction and simultaneous masks below are needed for more than one batch; iterating the old one-round example naively does not work because a second batch can use the revealed first partition. The theorem does not claim optimal constants versus r, the polynomial dependence in epsilon from the different constrained problem, or a computational/running-time lower bound beyond the oracle model.

## 2. A binary hierarchy with a positive symmetric operator and skew companion

Fix `r`. Start with a single cell, and at each of r levels divide every cell into two equal children. Let `m_j=2^j`, `m=m_r=2^r`. The m leaves are visible types, each of mass `1/m`. For now work in `R^m` with the ordinary Euclidean inner product. Define `H_j` to be vectors constant on level-j cells, `P_j` its orthogonal projection (uniform averaging), `W_j=H_j intersect H_{j-1}^perp`, and write `W_0=H_0`. The symbols P_j will later also denote corresponding projections in the fine ambient space; these agree on visible vectors.

Use the rational symmetric stochastic baseline

```
M^(0)=I/2+(P_0+...+P_{r-1})/(2r).
```

Its entries are at least `1/(2rm)`, and its least eigenvalue is at least 1/2. All P_i are nonnegative stochastic symmetric projections, `P_iP_j=P_min(i,j)`, and commute with M^(0). For all i,j<=r we have entrywise

```
0 <= P_i M^(0) P_j = P_min(i,j) M^(0) <= 2r M^(0).               (1a)
```

To see this for k=min(i,j)<r, multiplying the baseline by P_k preserves its P_l terms for l<k and replaces all higher P_l terms and I by P_k, giving total coefficient at most 1 on P_k. The baseline already contains P_k with coefficient 1/(2r). For k=r the product is the baseline itself. This simple positive hierarchy controls entrywise perturbations without paying an exponential-in-r factor at every step.

We construct inductively symmetric stochastic matrices `M^(j-1)=M^(0)+sum_{l<j}(T_l+T_l^T)` and rational vectors `v_j in H_j`, keeping (i) `P_1 v_j=b`, where b equals +1 on the first half and -1 on the second, and (ii) the skew compatibility

```
<x, diag(v_j) M^(j-1) y> = -<y, diag(v_j) M^(j-1) x>
                                  (x,y in H_{j-1}).              (1b)
```

Every T_l maps W_l into W_{l+1}, zero on W_l^perp. Each later coupling therefore kills H_{j-1}. At start `v_1=b`; (1b) holds on constants because M^(0) maps 1 to 1 and b has mean zero. We additionally ensure that every coupling perturbation has entrywise absolute value at most `M^(0)/(4r)`, so at all stages `3M^(0)/4 <= M^(j-1) <= 5M^(0)/4` entrywise, and the final total perturbation has absolute row sums at most 1/4. The construction below proves these guarantees while preserving (1b).

At step j<r abbreviate `M_j=M^(j-1)`, `p=P_{j-1}`, `V=diag(v_j)`, `vmax=||v_j||_infty`. The matrix `L=V M_j p` maps H_{j-1} into H_j since M_j has only block-tridiagonal couplings through W_j, and V is constant on level-j cells. It is zero on H_{j-1}^perp and its upper-left block `p L p` is skew by (1b). Extend it to a rational skew operator on H_j (zero on H_j^perp) by

```
A=L-L^T-p L p.
```

Indeed `A^T=-A`, `A p=L` (because `L^T p=(pL)^T=-pLp`), and the row/column space is in H_j. The residual operator that we must realize on W_j is

```
B=(A-V P_j M_j)(P_j-P_{j-1}).                                    (1c)
```

It maps W_j into H_j and kills W_j^perp. Rather than fixing a large branching map spanning every possible residual in advance, choose the next coupling *from this actual residual*. On every level-j cell choose child signs +1 and -1, giving vector s in W_{j+1}; denote its diagonal matrix by D_s. Set

```
K_j=384 r^3 vmax,   w_j=K_j s,    T_j=D_s B/K_j,
M^(j)=M_j+T_j+T_j^T, v_{j+1}=v_j+w_j.                            (1d)
```

T_j maps W_j into W_{j+1}, since multiplying any vector constant on a level-j cell by its two opposite child signs gives zero parent mean. The two maps T_j,T_j^T kill H_{j-1}; M^(j) remains symmetric stochastic because they also kill the all-ones vector. Every v_{j+1} has the same level-1 average b. The literal identity on y in W_j is

```
P_j (w_j * (T_j y)) = B y.
```

Here `*` is entrywise product, and this follows even without projection from `s_i^2=1`. For any y in H_{j-1}, adding T_j does not alter M_j y, which lies in H_j, and averaging `w_j * M_j y` gives zero. For y in W_j, M_j y lies in H_j, T_j^T y=0 and T_j y lies in W_{j+1}, so

```
P_j diag(v_{j+1}) M^(j) y = V P_j M_j y + B y = A y.
```

Together with the H_{j-1} identity and `A p=L` this holds on all H_j. As A is skew, it establishes (1b) at the next level. Notice that later couplings have not been assumed in this calculation; they do not act on the earlier domain. This is the reason binary branching suffices.

**Quantitative validity.** All absolute values in the next inequalities are entrywise. Under the inductive positive comparison, (1a) implies

```
|L|, |p L p| <= 3r vmax M^(0),   |A| <= 9r vmax M^(0),
|V P_j M_j| <= 3r vmax M^(0).
```

For example `|p L p|<=vmax p M_j p <= (5/4)vmax p M^(0)p <= (5/2)r vmax M^(0)`; analogous bounds apply to L and the term `V P_j M_j`. Symmetry of the baseline also bounds L^T. Since `|P_j-P_{j-1}|<=P_j+P_{j-1}`, applying (1a) on the right of (1c) gives `|B|<=48r^2 vmax M^(0)`. Thus

```
|T_j+T_j^T| <= 96r^2 vmax M^(0)/K_j = M^(0)/(4r).
```

This completes the inductive comparison and justifies all estimates. Every parent has both child signs, so `||v_{j+1}||_infty=(1+384r^3)||v_j||_infty` exactly; in particular `V_r=||v_r||_infty=(1+384r^3)^(r-1)`.

Set `v=v_r`, `M=M^(r-1)`. It is entrywise at least `1/(4rm)`, with row sums one. By symmetry and the summed absolute row bound on all perturbations its least eigenvalue is at least 1/4. Its block-tridiagonal form in W_0,...,W_r ensures `M H_j subset H_{j+1}` for every j<r. Finally use the preceding skew extension formula, now for `L=diag(v) M P_{r-1}`, on H_r=R^m, to get rational skew N with

```
N y = diag(v) M y       (y in H_{r-1}).                          (1)
```

In particular `N 1=v`, `1^T N=-v^T`, `sum_t v_t=0`, and `b^T v=b^T b=m>0`. Its absolute row sums are at most `3 V_r`: each of L, L^T, P_{r-1} L P_{r-1} has absolute row sums at most V_r, as M and P_{r-1} are nonnegative doubly stochastic and |diag(v)|<=V_r I entrywise. All data are rational and explicit. This completes the construction for arbitrary r, including r=1 where no intermediate perturbations occur.

## 3. A fine nonnegative quadratic cut with a strict visible half-gap

Set the positive rational `e=1/(32 r m V_r)`; then every quantity

```
p_t^+=(1+e v_t)/(2m), p_t^-=(1-e v_t)/(2m),
W_{tu}=(M_{tu}+e N_{tu})/(2m)
```

is strictly positive: `e |v_t|<=1/(32rm)`, and `M_{tu}+e N_{tu} >= 1/(4rm)-3/(32rm)=5/(32rm)`. Consequently `W_{tu}>=1/(16 r m^2)`. The plus and minus masses each sum to 1/2, `p_t^++p_t^-=1/m`, and W has row sums p^+ and column sums p^- by (1) at 1 and skew symmetry. We now use 2m fine coordinates `(+t,-t)` with these masses. Their total mass is one. On them use the weighted inner product `<x,y>_p=sum_i p_i x_i y_i`, weight matrix `D=diag(p)`. The visible H_j consists of vectors constant on the level-j cells, including equality of the two signs on each visible type; the orthogonal projection P_j for this weighted inner product is literal mass-averaging within cells, nonnegative, rational, and preserves the weighted sum of coordinates. In particular P_r forgets just the plus/minus sign. Set P_{r+1}=I.

Write `alpha_t=b_t p_t^+`, `beta_t=b_t p_t^-`, `s_0=sum_t alpha_t=-sum_t beta_t` (b has mean zero). Choose the rational matrix

```
Q_{tu}=alpha_t/m-beta_u/m-s_0/m^2.
```

Its row sums are alpha and column sums -beta. Set `h=e/8`. Since `p_t^+,p_t^-<=1/m`, `|b_t|=1`, and `|s_0|<=1/2`, we have `|Q_{tu}|<=3/m^2`. Hence `h |Q_{tu}|<=3/(256r m^3 V_r)<1/(16r m^2)`, so each `W_{tu} +/- h Q_{tu}` is strictly positive. Put directed weights from `+t` to `-u` equal to `(W_{tu}+hQ_{tu})/2`, and in the reverse direction `(W_{tu}-hQ_{tu})/2`. These define the continuous cut polynomial

```
F(x)=sum_{t,u} [(W_{tu}+h Q_{tu})/2 x_{+t}(1-x_{-u})
              +(W_{tu}-h Q_{tu})/2 x_{-u}(1-x_{+t})].            (4)
```

The domain is the whole cube `[0,1]^(2m)`. This polynomial is nonnegative there, is zero on 0 and 1, has all Hessian entries nonpositive, including zero diagonals, and is bounded above by the sum of all directed weights, 1/2. Its per-coordinate outgoing weight is `p_i(1+h b_t)/2`, and its incident undirected weight is p_i for either sign of type t.

**Hierarchy of gradients.** For `x in H_{r-1}` we may identify x with its visible m-vector y. From (1), the incident-neighbor weighted sum normalized by mass equals `(M y)_t` for either sign: the plus expression is `(M+eN)y/(1+e v_t)` coordinatewise, the minus one `(M-eN)y/(1-e v_t)`. Therefore at such x the weighted gradient is given identically on both signs by

```
(D^{-1} grad F(x))_{+t}=(D^{-1} grad F(x))_{-t}
      =(1+h b_t)/2 -(M y)_t.                                    (5)
```

As M maps H_{j-1} into H_j and b in H_1, we have `D^{-1} grad F(x) in H_j` for all `x in H_{j-1} intersect cube`, every `j=1,...,r`.

**Strict gap.** For any x in `H_r intersect cube` write its visible value vector as `1/2+z`. Literal expansion of (4), using the fact that the sum of all directed weights is 1/2, the outgoing weights above, and skewness of N, gives

```
F(x)=1/8 + h b^T z/(2m) - z^T M z/(2m)
   <= B:=1/8+h^2 b^T M^{-1} b/(8m).                             (6)
```

The inequality maximizes the concave quadratic over all real z, so it remains valid on the cube. On the other hand at `x^*` that selects all plus and no minus coordinates, (4) gives

```
L:=F(x^*)=1/4+h e b^T v/(4m).                                  (7)
```

The spectral bound gives `b^T M^{-1} b<=4m`. With `b^T v=m` and `h=e/8`, the strict positive rational gap obeys

```
g=L/2-B = h e/8 - h^2 b^T M^{-1} b/(8m) >= e^2/128.
``` We only need a lower bound L on the true optimum, not equality. For comparison with the conditional upper bound of Li--Liu--Vondrak, the true quadratic optimum is also at most `1/4+3h/2`: for each plus/minus pair, `x_+(1-x_-)+x_-(1-x_+)<=1` on the cube, the perturbation contributes at most `h |Q|/2`, and `sum W=1/2`, `sum |Q|<=3`. The smoothed optimum differs by at most eta, and the balanced uniform density value approaches `1/8` as r grows (and eta tends to zero). A uniform random subset of a large clone instance concentrates at this density. Thus the relevant random-set deficit from half tends to zero as r grows, exactly the regime not covered by a fixed-round guarantee at a fixed positive random-set deficit. The gap (6)--(7) persists under sufficiently small uniform smoothing. Crucially, one extra gradient layer is exposed at each previous partition, despite all visible solutions after the prescribed r layers being strictly below half of the planted value.

## 4. Simultaneous exact masking by bounded-degree polynomials

We prove the general smoothing step needed here, rather than assuming that a one-mask lemma can be iterated without interfering with earlier masks. The key device is to truncate each orthogonal layer separately, then apply a single slow cutoff to the sum of all higher truncated layers. This gives monotone blend coefficients and exactly eliminates dependencies on unrevealed layers, without recursive products of mask functions.

Let finite nested projections P_0,...,P_{r+1}=I be mass averages on a partition hierarchy (not necessarily equal fine masses). Let a nonnegative twice continuously differentiable F on the cube have all Hessian entries nonpositive, rational quadratic coefficients in our application, and `D^{-1} grad F(x) in H_j` on H_{j-1}, j=1,...,r. For any prescribed rational `eta>0`, construct a nonnegative C^2 DR-submodular G with `||G-F||_infty <= eta` and a rational squared-distance threshold `delta2>0` so that:

```
G(x)=G(P_k x) whenever ||x-P_{k-1}x||_p^2 <= delta2,
                                 k=1,...,r.                    (8)
```

If F vanishes on 0 and 1 then G does too. If F is a rational quadratic and all projection/mass data rational, G is rational piecewise polynomial of degree at most 62, independent of r. All piece coefficients are independent of the later clone count N.

First take rational `c>0` with `c/4<=eta/2`, and reserve the invariant function `q(x)=c sigma(x)(1-sigma(x))`, `sigma(x)=sum_i p_i x_i`. This lies in `[0,c/4]`, is invariant under every P_j, and has Hessian entry `-2c p_i p_l`. Let `mu=c (min_i p_i)^2/r`. All P_i are nonnegative stochastic averaging matrices and satisfy `P_iP_j=P_min(i,j)` and `P_i^T D=D P_i`. Thus `F(P_i x)` has entrywise nonpositive Hessian.

Write `Q_l=P_l-P_{l-1}` and `q_l=||Q_l x||_p^2` for `l=1,...,r+1`. The Q_l are pairwise orthogonal projections in the weighted inner product. Define `Delta_j=F(P_jx)-F(P_{j+1}x)` and `s_j=q_j+q_{j+1}=||(P_{j+1}-P_{j-1})x||_p^2`. Uniformly on the cube, for some finite C independent of all cutoffs,

```
|Delta_j| <= C s_j,   ||grad Delta_j|| <= C sqrt(s_j).           (9)
```

To prove this, compare P_j x and P_{j+1}x to `z=P_{j-1}x`; both differ from z in weighted norm by at most sqrt(s_j). The first-order Taylor difference cancels because the weighted gradient at z is in H_j, orthogonal to `(P_{j+1}-P_j)x`. For the ordinary gradient difference, at z we have `P_j^T grad F(z)=P_{j+1}^T grad F(z)` by `P_i^T D=D P_i`; uniform Hessian boundedness then establishes (9) in ordinary Euclidean norms (equivalent to the fixed weighted norm).

**A rational slow cutoff of squared distance.** Fix a large integer K and a positive rational outer squared-radius A<=1. Divide the interval `[A 2^-K, A]` into K dyadic annuli `[a,2a]`, traversed from inner to outer. On the j-th annulus counting from zero, put

```
phi(s)=1-(j+H((s-a)/a))/K,   H(u)=10u^3-15u^4+6u^5.
```

Set phi=1 below the inner endpoint and 0 above the outer endpoint. H is monotone from 0 to 1 and has zero first and second derivatives at the endpoints. Hence phi is C^2, nonincreasing, and lies in [0,1]. Throughout the transition,

```
|s phi'(s)|+|s^2 phi''(s)| <= C_0/K                             (10)
```

for an absolute constant C_0. All parts are rational polynomials of degree at most five in s.

**Truncating each layer.** Set `delta2=A 2^-K/(4(r+1))`; this is the squared-distance tolerance. Define a smooth scalar function theta(z) for z>=0 by

```
theta(z)=0                      when z<=delta2,
theta(z)=z H((z-delta2)/delta2) when delta2<z<2 delta2,
theta(z)=z                      when z>=2 delta2.
```

It is nonnegative, nondecreasing and C^2, and has `0<=z-theta(z)<=2 delta2`, `|theta'(z)|<=C_5`, `|z theta''(z)|<=C_5` for an absolute constant C_5. These derivative bounds follow from the quintic H and from z<=2 delta2 on the transition; the endpoint derivative identities match the two flat/linear pieces. Its parts are rational polynomials of degree at most six in z. Define

```
S_j(x)=sum_{l=j}^{r+1} theta(q_l(x)),  u_j(x)=phi(S_j(x)), j=1,...,r.
```

The tails decrease with j, so `0<=u_1<=u_2<=...<=u_r<=1`. Moreover `sum_{l>=j} q_l <= S_j + 2(r+1)delta2 = S_j + A 2^-K/2`. On the transition of phi, `S_j>=A 2^-K`, hence the raw tail sum is at most `(3/2)S_j`. On the support of phi it is at most `(3/2)A`.

There are absolute bounds for the differential of S_j in weighted orthogonal layer coordinates. Put `z=D^{1/2} x`, `E_l=D^{1/2} Q_l D^{-1/2}`; the E_l are pairwise orthogonal ordinary orthogonal projections. Then `q_l=||E_l z||^2`, and the ordinary gradient in z coordinates is `2 sum_{l>=j} theta'(q_l) E_l z`, of norm at most `2 C_5 sqrt(sum_{l>=j} q_l)`. The Hessian is block diagonal on the orthogonal ranges E_l, each block of the form `2 theta'(q_l) E_l + 4 theta''(q_l) (E_l z)(E_l z)^T`, with norm bounded by an absolute constant. Passing back to x multiplies gradient and Hessian norm by at most `sqrt(max p_i)<=1` and `max p_i<=1` respectively. Thus on the transition,

```
||grad S_j|| <= C_6 sqrt(S_j),   ||Hess S_j|| <= C_6
```

for absolute C_6. By the chain rule and (10), `sqrt(S_j)||grad u_j||+S_j||Hess u_j||<=C_7/K` on the transition, for another absolute constant. Outside the transition both derivatives of u_j vanish, including the endpoints.

**One bounded-degree sum.** Set

```
G_0(x)=F(P_{r+1}x) + sum_{j=1}^r u_j(x) Delta_j(x),
G(x)=G_0(x)+q(x).                                               (11)
```

Because u_j are ordered, G_0 is a literal convex combination of F(P_i x): its weights for i=1 are u_1, for 2<=i<=r are `u_i-u_{i-1}`, and for i=r+1 are `1-u_r`. This proves nonnegativity and the bound of G_0 by the min/max of F on the cube. Ignoring derivatives of the cutoff weights, the Hessian is the same convex combination of the Hessians of F(P_i x), all entrywise nonpositive. The only other contributions from term j are

```
(grad u_j)(grad Delta_j)^T+(grad Delta_j)(grad u_j)^T
+ Delta_j Hess u_j.
```

On the cutoff transition, `s_j<=sum_{l>=j}q_l<=3 S_j/2`; applying (9) and the scaled derivative bounds shows each entry of the displayed error sum for term j is at most `C_8/K` in absolute value, with C_8 proportional to the fixed C in (9). It is zero otherwise. Choose K large enough that `C_8/K<=mu`. Therefore the Hessian of G_0 has entries at most r mu, and the invariant q makes them strictly negative. This proves DR-submodularity. On the cutoff support `s_j<=3 A/2`, so `|u_j Delta_j| <= (3/2) C A`; choose the rational A small enough that their sum is <=eta/2 (for example `A<=eta/(4r(1+C))`). Together with q's bound this gives the required closeness. There is no circular parameter choice: C, C_8 and mu do not depend on A, K or delta2, and delta2 is fixed from the other parameters. At the two constant vertices 0 and 1 the construction preserves F, because all projections fix the vertices and q vanishes there.

Finally if `||x-P_{k-1}x||_p^2<=delta2`, then q_l<=delta2 for all l>=k, so those layers' theta values are exactly zero. Every u_j for j>=k is therefore one. Their terms in (11) telescope to `F(P_k x)`. For j<k, the cutoff only depends on the layers l<k, while Delta_j depends only on P_{j+1}x and hence on P_k x. The same holds for P_k x itself, which satisfies the distance condition by contraction. The invariant q also depends only on P_k x, proving (8) exactly. No leakage through a shallower cutoff depending on a finer coordinate is possible, because each finer truncated contribution is identically zero. This argument handles any number of masks simultaneously, without composing cutoff degrees.

The piecewise polynomial degree of G in the original x is at most 62: each squared layer norm is quadratic, its theta has degree at most six (so S_j has degree <=12), its phi has degree at most five (degree <=60 after composition), and Delta_j is quadratic. Adding all the terms and q does not increase that bound. The branch conditions use comparisons of rational polynomials. Apply the construction to (4) and (5) with `eta=g/8`. This bounded-degree variant is important for exact value oracles, and it also permits one common polynomial-range integer scaling across all queries (Section 6), rather than invoking approximate indistinguishability.

## 5. Clone refinement and the actual r-round lower bound

Let N be any sufficiently large multiple of the common denominator of all p_i. Partition `[N]` uniformly at random into labeled fine classes C_i of sizes `N p_i`. This induces the nested partitions through H_r by coalescing types according to the preassigned hierarchy, with level zero the single ground set. For any subset A define its density vector `x_i(A)=|A intersect C_i|/(N p_i)` and set

```
f(A)=G(x(A)).                                                   (12)
```

The value lies in `[0,1/2+eta]`, is nonnegative, and f(empty)=f([N])=0. Diminishing returns follows by integrating the corresponding partial derivative of G along the segment of length `1/(N p_i)` when a class-i element is inserted: the gradient is coordinatewise nonincreasing because all Hessian entries are nonpositive. This also handles two different elements in the same class. The exact values are rational with a common denominator of the form `C_r N^62`, for an integer C_r depending only on the construction for r. Section 6 proves this explicitly and bounds its growth. Scale the entire oracle by this positive integer, if desired; submodularity, normalization and every approximation ratio are unchanged, and the answers are nonnegative integers. The argument below can equivalently use the unscaled values, since the scale factor is independent of the random partition.

The planted all-plus subset realizes x^*, so the optimum O satisfies `O>=L-eta`. Also `O<=1/2+eta<1` (decrease eta if necessary). If `x(A)` is sufficiently close to H_r, then uniform continuity (or the explicit Lipschitz bound for F on the cube) gives `F(x(A))<=B+g/8`. Consequently `f(A)<=B+g/8+eta<=L/2-3g/4`, which is at most `O/2-g/2` because `O>=L-eta`, `eta<=g/8`. In particular `f(A)/O<=1/2-g/2` since O<=1. Fix a positive distance threshold `rho_out` small enough for this continuity estimate in weighted norm.

We now compare the exact oracle execution to an artificial one in which progressively more partitions are revealed to a simulator. For any randomized algorithm fix all random coins first. At the beginning of batch k, the simulator has only exposed the level-(k-1) partition. The algorithm's queries in this batch (under the artificial transcript so far) depend only on this partition, because all earlier answers were so determined. Reveal the level-k partition to the simulator, and return the exact artificial value `G(P_k x)` for each query x. This requires only the level-k class sizes of A. The value is fully determined, even if not equal to (12) for an atypical query. The algorithm may use all these exact real numbers and arbitrary uncharged computation, and may know the entire construction. We have not made an assumption that it only sees approximate oracle values or that it must query its output. One may define the algorithm on any artificial inconsistent transcript arbitrarily if necessary, with the same resource caps.

For each query subset A chosen under the artificial transcript before the k-th reveal, condition on the level-(k-1) partition and all prior artificial data. The conditional fine partition within each such parent cell is uniform among refinements of the prescribed class sizes. The count of A in any fine class C_i contained in the parent is hypergeometric, and its expected fraction equals the fraction of A in that parent. In symbols its density concentrates about `(P_{k-1}x(A))_i`, which is the known parent density. Let `p_min=min_i p_i>0`. For any fixed `rho>0`, the hypergeometric Hoeffding inequality yields, for each fine coordinate, failure probability at most `2 exp(-2 N p_min rho^2)` for deviation more than rho. By a union bound over the 2m fine classes and because their weights sum to one, the weighted-norm distance failure probability is at most `4m exp(-2 N p_min rho^2)`. This conditional bound holds regardless of the previous artificial transcript; it does not condition on the true transcript or on past good concentration events.

Take `rho=min(sqrt(delta2),rho_out)>0`. With probability at least `1-4m(Q+1) exp(-2 N p_min rho^2)`, where Q is the total number of oracle queries, every artificial query in batch k lies within distance rho of H_{k-1}, and the final returned subset lies within distance rho of H_r. The latter uses exactly the same conditional argument after exposing level r, since the artificial output depends only on the level-r partition. This union bound applies to queries chosen adaptively in the artificial execution; no conditional independence between good events is needed. When all good events hold, inductively (8) shows the actual and artificial oracle transcripts are identical, so their outputs coincide.

Choose `a_r = p_min rho^2`; for Q<=exp(a_r N), the failure probability tends to zero exponentially in N, and is <=g/4 for sufficiently large N. On the good event the output's ratio is at most `1/2-g/2`; on the bad event any actual output ratio is <=1. Therefore the expected ratio over the partition distribution is at most `1/2-g/4` (using the looser additive failure bound). This holds for every fixing of the algorithm's random coins, and hence also for the randomized algorithm. Some actual partition must have expected approximation ratio <=`1/2-g/4`; set `c_r=g/4>=e^2/512`. The explicit V_r and m in Section 2 yield the bound in Section 1. This proves the theorem, with explicit constructible constants, and an exponential rather than merely superpolynomial query lower bound for each fixed number of rounds. It also shows why the final output, even unqueried, cannot defeat the hidden final sign layer.

## 6. Uniform growing-round dependence and polynomial integer range

The main proof treats each r as fixed. For clarity we track enough constants to obtain a growing-r lower bound at the literal half boundary, including control of integer oracle values. All logarithms in this section may be taken to base two; absolute constants can be enlarged freely. Write `A_r=2^{O(r log(2r))}` for quantities bounded above by such an expression, where each occurrence can use a different absolute exponent. The reciprocal e, reciprocal lower gap bound `128/e^2`, and `1/g` all satisfy this bound. We have `1/(4m)<=p_i<=1/m`; the norm equivalence gives Euclidean operator norm at most 2 for every weighted orthogonal P_j, and Euclidean norm at most `2 sqrt(m)||u||_p`. Absolute row sums of the symmetric Hessian of (4) are p_i, hence its Euclidean operator norm is at most 1, and its gradient has absolute entries at most p_i on the cube, hence Euclidean norm at most 1. This means the constants C in (9) can be bounded by an absolute polynomial in m (use the weighted norm equivalence and Taylor along the two segments to z). All other scaled derivative bounds in Section 4 are absolute except C_8, which is at most a fixed multiple of this C.

Take `eta=g/8`, `c=eta`, and choose `A=eta/(U(m) r)` for a fixed sufficiently large rational polynomial U, which fulfills the closeness condition. The parameter `mu=c (min_i p_i)^2/r` obeys `1/mu<=A_r`. Choose an integer `K<=A_r` large enough for the cross-Hessian error (e.g. the ceiling of a sufficiently large polynomial in m times `1/mu`). Then `delta2=A 2^-K/(4(r+1))` satisfies `log(1/delta2)<=A_r`. For the output distance choose `rho_out=g/(16 sqrt(m))` or any rational within a factor two below: the Euclidean gradient norm of F is at most one, so closeness in weighted norm bounds its variation by `2 sqrt(m) rho_out<=g/8`. Thus the single rho used in Section 5 can be chosen with `rho>=2^{-A_r}`. In particular `a_r=p_min rho^2 >= 2^{-2^{O(r log(2r))}}`.

**Common denominators and global integer scaling.** All v_j and K_j in the binary construction are integers; `V_r` is integer. The fine masses `p_t^+/-=(1+/- e v_t)/(2m)` have common denominator dividing `D_r=64 r m^2 V_r`, so `D_r<=A_r`. Write `p_i=a_i/D_r` with positive integer a_i and put `T_r=product_i a_i`. Its bit length is at most `2m log D_r <= A_r`. For any actual clone subset, every density x_i has denominator dividing `N T_r`. The weighted averaging matrices P_j on fine coordinates have entries with denominators dividing D_r (the visible level-j cell masses are exactly 2^-j; P_{r+1} is identity). Thus each q_l at a density input has denominator dividing `D_r^3 (N T_r)^2`.

All F coefficients and the scalar parameters used in the mask have bit lengths <=A_r. Here is direct justification, including the exact gap choice: M^(0) has common denominator dividing `2rm`; at each of fewer than r steps (1c)--(1d), the prior common denominator is multiplied by at most `m^8 K_j` (every projection on R^m has denominator dividing m, and v_j is integer; this overcounts all nested multiplications). The same skew extension formula adds at most a factor `m^3` for N. Hence the common denominators and all entry bit lengths of M,N are `O(r^2 log(2r))` bits, using their absolute bounds. The choice of e,h and the rational formulas in Section 3 preserve this bound up to absolute polynomial factors in r. The scalar `b^T M^-1 b` has bit length at most `O(m (log m + r^2 log(2r)))` by clearing the common denominator and using determinant/adjugate bounds for integer matrices (row Euclidean norm bounds their determinants). Thus g,eta,c,mu,A, and the integer K chosen above have bit lengths <=A_r. The scalar delta2 has bit length <=A_r as well since it introduces a denominator power of two with exponent K. All mask piece coefficients use fixed-degree arithmetic in these parameters and powers of two through K; their bit lengths are <=A_r. There are only O(K+1) scalar pieces for phi and three for theta. Let H_theta and H_phi be positive integers each divisible by every denominator of the corresponding scalar polynomial's coefficients. Taking the product of those denominators suffices, and their bit lengths are bounded by A_r (products of two quantities `2^{O(r log(2r))}` stay within that notation).

It follows from degree at most six that each theta(q_l), and hence their sum S_j, has denominator dividing `H_theta [D_r^3 (N T_r)^2]^6`. Applying phi of degree at most five gives denominator dividing `H_phi [H_theta D_r^18 (N T_r)^12]^5`. Each F(P_j x) has denominator dividing `H_F D_r^2 (N T_r)^2` for a common fixed coefficient denominator H_F of F, with bit length <=A_r; the invariant quadratic q has an analogous denominator including c and D_r. Taking the product of the fixed rational factors and using the single power 62 of N and of T_r yields one common integer `C_r N^62` divisible by the denominator of every possible G(x). If desired enlarge C_r by the fixed factor `D_r^62` to cover artificial projected density inputs P_k x as well (the only additional input denominator divides D_r). Its prefactor obeys `log C_r<=A_r`, and does not depend on the partition, the query, or the branch of the cutoffs. This is a fixed-degree common denominator across all queries, not a separate rounding of their values. As `0<=G<=1`, multiplying the oracle by it gives exact nonnegative integer values at most `C_r N^62`. At fixed r this is polynomial in N.

For arbitrary ground set size N use the largest multiple `N'=floor(N/D_r)D_r` and pad by `N-N'` dummy elements, whose inclusion does not affect the value. The composition with deletion of dummy coordinates preserves submodularity, and an algorithm for N inputs would give one on the core N' using the same round/query bound. Even revealing the dummy positions does not help the core. Scale the oracle on the core by `C_r (N')^62` and keep dummy padding independent of the scale.

For all sufficiently large N let `r_N=floor(c_0 log log N / log log log N)`, with absolute `c_0>0` sufficiently small. The bounds above give `2^{O(r_N log(2r_N))}<=(log N)^(1/2)` (by decreasing c_0 to meet all of them), hence `N'=N-O(D_{r_N})=N(1-o(1))`, `a_{r_N} N'=N^{1-o(1)}`, and `C_{r_N} <= 2^sqrt(log N) = N^{o(1)}`. The actual scaled oracle values are therefore at most `N^63` for all large N. A polynomial query budget `Q<=N^C` for any fixed C has transcript failure `4m(Q+1)exp(-2a_{r_N}N')`, which is exponentially smaller than `g/4>=2^{-O(r_N log(2r_N))}`. Thus the same proof at this r_N gives a strictly sub-half expected approximation on some size-N input. Any algorithm with fewer rounds can be padded using empty rounds. This establishes the claimed `Omega(log log N / log log log N)` lower bound on rounds for an exact 1/2 guarantee with polynomial query complexity for all large N, even with a fixed polynomial range of nonnegative exact integer values, and hence O(log N)-bit oracle answers. We do not claim a matching bound or a stronger uniform growing-r estimate.

## 7. Scope and reproducibility

This is a qualitative separation for every finite number of batches, not the sharp approximation/adaptivity curve. The smoothing can have very large r-dependent constants. Beyond the near-logarithmic accuracy lower bound and the stated iterated-logarithmic input-length lower bound, no sharper dependence on epsilon or N is claimed, about stronger parallel access to a multilinear-extension oracle, about concrete graph input algorithms, or about real GPU elapsed time.

The mathematical proof establishes the all-r and all-small-smoothing argument. `verify.py` independently constructs finite rational M,N,v, all weighted gradient identities, checks the exact cut gap and true fractional quadratic formula, and exercises the two C^2 rational piecewise-polynomial switches, monotone tail coefficients, exact nested reveal on literal fine density vectors, and degree/common-denominator scaling of finite tests. These are exact checks of finite proof components; they are not a replacement for the uniform analytic Hessian and probabilistic arguments.
