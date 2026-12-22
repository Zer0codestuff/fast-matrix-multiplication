# F578. Arbitrary-phase pressure with paid macroscopic exits and microscopic recurrence in one action

Extends F574/F577 from fixed-size logarithmic shifts to hybrid actions, allowing polynomially many paid children at a macroscopically different normalized shape. These children's prices come from the **unknown** phase profiles; they are not exogenous floors. This captures e.g. an exact small outer stencil where some slots recurse on comparably sized subproducts and others tile into polynomially smaller blocks. No claim that these examples improve unrestricted MM.

## Model

Use the F574 finite phase graph and microscopic child list, and optionally the F577 compact controls/locally Lipschitz shape-dependent microscopic shifts. In addition an action can have finitely many groups indexed j of *paid* macroscopic children. A group has one phase t_j; its cardinality K_j satisfies log K_j / L → beta_j(x,a)≥0; the normalized shape of **every** child in that group tends uniformly to T_j(x,a) in the closed positive orthant. The positive integer count, child geometry and any external prices are consistent locally uniformly along the matching exact actions. Functions beta_j and T_j are continuous in x and a; T_j is locally Lipschitz in x uniformly in a in the interior. Fix positive linear Q=q·x and phase offsets for a microscopic shape-Lyapunov bound as in F575. Require **Q(T_j(x,a))<Q(x)** for each macro group at positive interior points, with positive margin uniformly on compact interior neighborhoods over the relevant controls. For actual cutoff termination/linear overhead, assume each true edge, including macro edges, preserves strict decreasing true weighted shape potential with a fixed positive margin once N and the chosen fixed thin cutoff allow a template (or ensure finite recursion and the same face/cutoff prices separately). This is separate from the normalized limit inequality near coordinate faces. Each recursive action contains some actual child, but it can have **no microscopic** child. F574 allows opaque known floors, and phase-specific nonrecursive stops may remain. 

Macro branch floor at a candidate vector W is
```
b_{a,j}^{W}(x) = beta_j(x,a)+W_{t_j}(T_j(x,a)).
```
Use all these floors, as well as any known b_a, in the strict upper and nonstrict lower action eligibility of F574. Macro groups never occur as matrix entries in the microscopic test. The complete result is again existence/uniqueness/locally-uniform convergence to the continuous bounded vector profile. Homogeneity if the model has the corresponding scale consistency. This allows pure macroscopic actions (eligible zero row) and arbitrary mixed phase cycles through the macro groups.

## Proof delta

**Relaxed tests:** At an upper contact with root price z, if beta+u_t(Tx)<z, the entire group's cost is o(root cost), not just each child. This follows from uniform child-shape concentration and the definition of the upper envelope, even if T hits a coordinate face. At a lower contact, any minimizing action along a convergent subsequence has every macro floor beta+v_t(Tx)≤z, because all children in a group have normalized price at least v_t(Tx)−o(1), uniformly by the lower envelope, and there are exp(L beta+o(L)) of them. Exact paid sums are essential. The rest of the block lemma and the tests are unchanged, including zero microscopic rows. For a fixed lower-contact x, the nonstrict action sets are compact in the compact-control case: beta+v_t(T(x,a)) is LSC in a and the ≤z sets are closed. For upper approximation the analogous USC yields open strict conditions, adequate for approximating a chosen action.

**Nonlocal comparison at a doubled gap:** Perturb all upper components downward by psi(x)=eps[Q(x)+1/(R−Q(x))]. At maximizing s,x,y with gap Δ=u_s(x)−psi(x)−v_s(y)>0, make the F574 tie class I and lower admissible block B with ρ≤1. For a fixed selected action and a macro group satisfying beta(y,a)+v_t(T(y,a))≤z=v_s(y), apply the very same doubled maximum at the transformed points X=T(x,a), Y=T(y,a). Both are in the doubled comparison domain, because weighted shape strictly shrinks. It gives
```
u_t(X)−psi(X)−v_t(Y)
 ≤ Δ + (||X−Y||²−||x−y||²)/(2 eta)
 = Δ+o(1),
```
uniformly, since local Lipschitz control plus the standard doubled estimate ||x−y||²/eta→0. Therefore
```
beta(x,a)+u_t(X)
 ≤ z+Δ+psi(X)+o(1)
 = u_s(x)−[psi(x)−psi(X)]+o(1) < u_s(x).
```
The last strict gap is the uniform positive contraction in Q on the comparison's compact neighborhood and monotonicity of psi in Q. Continuity of beta gives its o(1). Thus all macroscopic groups of the selected lower block are **strictly** admissible for the upper test despite exact ties on the lower side and despite unknown profiles. The microscopic children outside B are treated with the F574 pointwise phase-gap argument, and microscopic weights on B are compared with F575/F577 as applicable. This contradicts the upper test. Zero matrices cause no difficulty.

The nonlocal step needs strict Lyapunov decrease of T or some other source of strict comparison margin; this proof does not cover isovolumetric macroscopic motions. It also does not treat general exponential distributions of shapes within a group or globally unconstrained branching.

## Exact physical fixtures: one Strassen slot macro-tiled

Fix alpha=1/2. For an ordinary integer slot of shape N=(r,k,c), set block width w_j=ceil(sqrt(N_j)); split the three axes into ceil(N_j/w_j) blocks, padding tails. Each local leaf is an ordinary MM of shape w. This is exact by the ordinary block dot-product incidence identity. The group has T(x)=alpha*x and beta(x)=(1−alpha)S(x) in normalized log shapes; the prefactor from an enclosing half-size slot does not affect the exponents. Micro slots use ordinary (possibly padded) Strassen halves. All groups are physical exact product identities over Q. Additional output accumulation in macrotile costs at most the sum of output-face sizes of the paid leaves.

Let B offer pure Strassen, and let A continue only with six ordinary A halves and one half slot macro-tiled into B leaves; both can also stop classically. Denote w=log_2(7), m=min x_i. Pure B gives U_B(x)=S(x)−(3−w)m. The single outgoing macro group's floor equals F(x)=S(x)−alpha(3−w)m. Root A cannot beat F because it stops classically or pays that entire group. Conversely take the six A children down to thin shape. At normalized depth t per coordinate, their total macro-exit exponent is log_2(6)*t+F(x−t*1); its derivative is log_2(6)−3+alpha(3−w)<0. The final thin price is no larger, and O(L) depth levels do not change the exponent; this gives exactly U_A=F. B's square exponent is w, A's is (3+w)/2. This evaluation can also be proved directly with the unrolled scalar sums and independent cutoff estimates. It is not a speed improvement over B.

Now instead make B mirror A with six ordinary B halves and one macro group of A. There is no mandatory visit to an all-classical phase. Yet both exponents become classical. In fact F578 gives homogeneous U for this fixed physical model. Write gain V_s=S−U_s≥0. Both stopping and continuing imply U_A(x)≥beta(x)+U_B(alpha*x): the classical cost cannot be smaller than that quantity because U_B≤S. Thus V_A(x)≤V_B(alpha*x)=alpha V_B(x); symmetrically V_B≤alpha V_A, so V_A=V_B=0. Equivalently, traverse a finite number of macro group layers and then send that finite number to infinity after taking L→∞. Ignoring the macro groups would falsely suggest log_2(6) on a square -- even less than Strassen, though all stencils are exact. This specifically falsifies treating polynomially many small leaves as negligible by their individual prices.

`F578_verify_hybrid_macro.py` checks the 64 Strassen coefficients, exact physical tiling incidence for all small shapes 1..7 on each axis (including tails), and exact dyadic finite costs for the one-way vs two-way macro fixtures. Numerical normalized exponents used for illustration are not the theorem proof.
