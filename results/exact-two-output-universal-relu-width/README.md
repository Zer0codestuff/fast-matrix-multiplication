# Exact uniform universal ReLU width for two outputs in every input dimension

**New result.** For every integer \(n\ge1\), the least width for arbitrary-depth ordinary ReLU networks to approximate every continuous map \(\mathbb R^n\to\mathbb R^2\) uniformly on compact sets is exactly \(n+2\). The same holds for any fixed Leaky-ReLU with negative-side slope in (0,1). The lower bound applies to every continuous monotone scalar activation, even allowing a different such activation at each layer. For \(n\ge2\) a degree-at-most-three polynomial with integer coefficients witnesses the lower bound on the same unit annulus in every dimension, with error gap at least \(1/512\).

The proof replaces the full-projective-immersion requirement in Chu–Weinkove (October 2026) by a pairwise differential criterion. In addition to resolving the full two-output slice, it yields further exact-width families for arbitrarily many outputs, with an explicit symmetric-Clifford construction. It is an approximation-theory result, not a training algorithm, hardware measurement, Lp lower bound, or finite-depth expressivity assertion.

## 1. Scope and direct prior art

Use the usual feedforward architecture (affine maps, coordinatewise continuous monotone activations between affine maps), with width the largest input, hidden, or output dimension. Compact-domain and compact-open universality are equivalent here by translating and scaling input cubes and extending target functions. No skip connections or auxiliary state outside the width count.

* Hanin–Sellke, [Approximating Continuous Functions by ReLU Nets of Minimal Width](https://arxiv.org/abs/1710.11278), Theorem 1: the general ReLU upper bound is input plus output dimension. Their scalar result is sharp. The upper extends to fixed Leaky-ReLU, as also stated in the next source.
* Chu–Weinkove, [The minimal width of neural networks and immersions of real projective space](https://arxiv.org/html/2610.20229v1), October 14 2026, Theorem 1.1 and Corollary 1.1: under a smooth immersion of RP^(n−1) in R^n they obtain the lower bound n+min(n,m); the displayed exact cases are n=2,3,4,7,8 and m≤n. Their introduction explicitly leaves most pairs open. We use their odd-homotopy persistence theorem (Theorem 2.1), not their immersion construction. Their §5 also explains the standard smooth-diffeomorphism lifting of monotone networks.
* Hwang, [Minimum Width for Deep, Narrow MLP: A Diffeomorphism Approach](https://proceedings.neurips.cc/paper_files/paper/2025/hash/d6db7eb6245ec0c6e45f445956994143-Abstract-Conference.html), NeurIPS 2025, gives the exact 2→2 case and a general diffeomorphism characterization. Park–Yun–Lee–Shin, [Minimum Width for Universal Approximation](https://arxiv.org/abs/2006.08859), ICLR 2021, prove ReLU 1→2. These small cases are not claimed new.
* Current 2025–26 direct search, including [Minimum Width for Universal Approximation Using Squashable Activation Functions](https://proceedings.mlr.press/v267/shin25b.html), ICML 2025, and [Expanders meet expressivity](https://arxiv.org/abs/2612.41170), Dec 24 2026, found no equal-scope uniform two-output all-input-dimensions theorem. The latter is a scalar-output minimum-width architecture result. Earlier contrary uniform-width claims are discussed and corrected in Hwang (NeurIPS 2025).

## 2. A joint differential criterion without immersions

Let S be the unit sphere S^(n−1) in R^n (including S^0 if n=1). Let f be smooth on an open neighborhood of S, taking values in R^m, and assume

    f(x) = f(−x), for x∈S,
    L_x=(Df_x, −Df_{−x}): R^n⊕R^n → R^m is onto for every x∈S.   (1)

Then every continuous-monotone network approximating f sufficiently well on a fixed compact neighborhood of S has width at least n+m. In particular this applies when Df_x is individually onto for every x∈S. This can only arise for m≤n+1, because the two tangent images at opposite sphere points agree and there are only two additional radial directions.

Proof. Write S_0(a,b)=(b,a) for the swap on R^n⊕R^n. The smooth right inverse R_x=L_x^T(L_xL_x^T)^−1 has L_xR_x=I, and L_{−x}=−L_x S_0 gives R_{−x}=−S_0R_x. Write R_x w=(u_x(w),v_x(w)) and define

    p(x,w)=x+u_x(w), q(x,w)=−x+v_x(w).

For sufficiently small δ>0, all p,q for |w|≤δ lie in a chosen compact annulus A inside the neighborhood of S, and p≠q, by boundedness of R_x on S. On M=S×closed B^m_δ the free involution τ(x,w)=(−x,−w) exchanges p,q. A uniform Taylor bound gives

    f(p(x,w))−f(q(x,w))=w+O(|w|²).

Choose δ so that the remainder has norm at most δ/4 on |w|=δ. For every smooth g with sup_A |g−f|≤δ/8, the difference g(p)−g(q) on that boundary differs from w by at most δ/2.

For any smooth h:A→R^(n−1), use the straight-line homotopy between maps M→R^(n−1+m)

    F_0(x,w)=(x_1,...,x_{n−1},w),
    F_1(x,w)=(h(p)−h(q), g(p)−g(q)).

Both maps are odd under τ; the last m coordinates of the homotopy cannot vanish on the boundary. F_0 has precisely two zeros (±e_n,0), interchanged by τ, each regular (the coordinate chart is valid at either pole). This also holds for n=1, where the initial component is empty and M consists of two disks. By Chu–Weinkove Theorem 2.1, F_1 has a zero. Consequently (g,h) is not injective on A.

To connect to networks, suppose a width at most W=n+m−1 network F approximates f on A arbitrarily well. Pad its affine maps to W×W maps and pad input with W−n zeros, retaining the original first coordinates at each layer and final m output coordinates. Perturb each padded affine map to an invertible affine map. Each continuous monotone scalar activation is approximable on its relevant compact interval by a smooth strictly monotone diffeomorphism of R onto R: mollify it locally, add a small identity term in the nondecreasing case (or negative identity in the nonincreasing case), then extend its derivative of strict sign so its tails diverge. On fixed A the finite composition converges uniformly to F by continuity and a layerwise compactness argument. The resulting lifted map is a smooth diffeomorphism Ψ:R^W→R^W, whose restriction to (x,0) has coordinates (g(x),h(x)) with g approximating F. The lift is injective, contradiction. This is the same lifting principle as Chu–Weinkove §5. A compactly supported smooth witness on all R^n is obtained by multiplying by a cutoff equal to one on a neighborhood of A; for the polynomial witnesses below no cutoff is needed.

Hence an elementary sufficient condition (1) implies the sharp width n+m for ReLU and fixed Leaky-ReLU with negative-side slope in (0,1) using the n+m upper bound. This proof uses neither an immersion of RP^(n−1) into R^n nor global evenness of f outside the sphere.

## 3. Uniform degree-three witnesses in every dimension; exact two-output theorem

For even n=2r, use symmetric A,B block-diagonal with r copies of

    A2 = [[1,0],[0,−1]],   B2 = [[0,1],[1,0]].

Put Q(x)=(x^T A x,x^T B x). For unit y=(c,s) write C_y=cA+sB. Each block satisfies C_y²=I. Thus on the unit sphere, DQ_x^T y=2 C_y x has norm 2; f=Q suffices.

For odd n=2r+1≥3, use the same r−1 copies on the last coordinates and first a block

    A3 = [[0,1,0],[1,0,0],[0,0,0]],
    B3 = [[0,0,1],[0,0,0],[1,0,0]].

Set Hx=(x_3,−x_2) referencing the first block, and define the integer polynomial

    f(x) = Q(x) + (||x||²−1) Hx.                         (2)

The vector v=(0,−s,c,0,...,0) is unit and spans the kernel of C_y. Its other eigenvalues are ±1 and C_y²=I−vv^T (both follow by multiplying the displayed blocks). For unit x set a=x^T C_y x and u=v^T x=y^T Hx. Then |a|≤1−u² since C_y vanishes along v and has operator norm one on v^⊥. On the sphere f=Q is even and

    Df_x^T y=2(C_y x+u x),
    ||Df_x^T y||²=4(1+2au)≥4/5.                         (3)

Indeed |au|≤|u|(1−u²)≤2/(3√3)<2/5, using the elementary maximum on [0,1]. Consequently Df_x has a smooth right inverse J_x with operator norm <2 for every x∈S, uniformly in n. No dimension-dependent eigenvalue separation or genericity is required.

Here is an explicit dimension-independent error gap for the stronger individually-surjective case. Let δ=1/64 and use

    p=x+J_xw, q=−x−J_{−x}w, |w|≤δ.

Then τ(x,w)=(−x,−w) exchanges p,q and p≠q, all in A={x:15/16≤||x||≤17/16}. Uniform Taylor remainder at unit x for offset z with ||z||≤1 is at most 5||z||²: the quadratic part contributes Q(z) with norm≤||z||² (take supremum over unit y); the cubic correction contributes 2(x·z)Hz+||z||²Hx+||z||²Hz with norm≤4||z||² because ||H||≤1. The even case only uses the first part. Therefore f(p)−f(q)=2w+error with norm(error)≤40δ² on |w|=δ. If a network F has sup_A||F−f||<1/512, choose its smooth lifted g with sup_A||g−F||<1/512, so total error in the f-difference is <4/512+40δ²<2δ. The odd homotopy of §2 works using last coordinates 2w instead of w, contradiction.

For n=1 take f on a neighborhood of {−1,1} with f(1+t)=(t,0) and f(−1−t)=(0,t). Both central values are zero, and L_x is onto because the two derivatives are independent. §2 applies with W=2. This also supplies a direct crossing argument covering any continuous monotone activation.

This proves the stated exact all-n two-output width result. For any actual output dimension m≥2, padding this target by zero coordinates also forces width≥n+2; the nontrivial exact statement is for m=2. The target dimensions and uniform topology matter: claims for Lp, nonmonotone activations, or fixed-depth architectures do not follow.

## 4. Explicit higher-output family through the joint criterion

Let P_1,...,P_k be real symmetric N×N matrices with P_i²=I and P_iP_j+P_jP_i=0 for i≠j. Thus P_y=Σ_i y_iP_i satisfies P_y²=||y||²I. For n=N and m≤k, the quadratic f_i(x)=x^T P_i x (select m of the matrices) is even and Df_x^T y=2P_y x; its norm is 2||y|| on the unit sphere. §2 gives exact width n+m.

More generally, let n=N−1 and E=e^⊥ for any unit e∈R^N. Identify E isometrically with R^n. Define b_i(x)=x^T P_i x and h_i(x)=e^T P_i x, then use

    f_i(x)= b_i(x)+(||x||²−1)h_i(x),    x∈E.            (4)

For unit x∈E decompose P_y x=T+a x+u e with T⊥x,e. Differentiating on E gives

    Df_x^T y=2(T+(a+u)x), Df_{−x}^T y=2(−T+(−a+u)x).

The sum of their squared norms is exactly 8||y||²; hence L_x is uniformly surjective. No isotropic-vector assumption and no individual full-rank condition are needed. Consequently exact width n+m also holds for n=N−1 and m≤k.

Explicit symmetric systems arise on N=2q from J_1,...,J_t real skew orthogonal pairwise anticommuting q×q matrices, by taking

    P_1=diag(I,−I), P_2=[[0,I],[I,0]],
    P_{i+2}=[[0,J_i],[−J_i,0]].

The Hurwitz–Radon construction (see Adams, [Vector Fields on Spheres](https://www.math.ens.psl.eu/~benoist/refs/Adams.pdf), introduction, linear-algebra theorem) supplies t=ρ(q)−1, where q=(odd)2^(4a+b), 0≤b≤3, and ρ(q)=8a+2^b. All identities follow directly by block multiplication, independently of any immersion of real projective space. Thus we get exact widths for n=2q or 2q−1 and m≤ρ(q)+1. This includes, e.g., arbitrary multiples N of 16 for 9 outputs, and unbounded output counts on suitably divisible dimensions. Integer signed-permutation Clifford controls through k=9 are in the exact fixture.

## 5. Formal projective bundle viewpoint (using a classical existence theorem)

For a pure topological sufficient condition, let γ denote the tautological real line over RP^(n−1), and \(\varepsilon\) the trivial line. Condition (1) can be realized by some smooth f even on S iff TRP^(n−1)⊕ε⊕γ admits a bundle epimorphism to the trivial m-plane bundle. In particular this is a criterion for the antipodal construction, not a characterization of all possible width obstructions.

Necessity: the even sphere restriction descends to b:RP^(n−1)→R^m. Decompose the radial derivative g(x)=Df_x x into its even and odd parts a(x),u(x); these give bundle maps from ε and γ respectively. Tangential images at x and −x coincide as subspaces. Their sum with the two radial images is exactly im Db+span(a,u), which is onto by (1).

Sufficiency: M=total(ε⊕γ) over RP^(n−1) is an open (n+1)-manifold. A smooth connection splits TM into the pullbacks of the base tangent bundle and the vertical bundle, hence the assumed epimorphism extends to TM. Phillips' classical theorem on submersions of open manifolds (Topology 6 (1967), 171–206, Theorem A, [DOI](https://doi.org/10.1016/0040-9383(67)90034-1)) produces a smooth submersion M→R^m. Take its value b and its two fiber derivatives a,u on the zero section. These descend or lift as above, and define f((1+t)x)=b([x])+t(a([x])+u(x)). The submersion derivative on the zero section gives (1). (The classical theorem's statement is also reproduced in Freed, [Bordism notes, Theorem 22.12](https://web.ma.utexas.edu/users/dafr/bordism.pdf). The explicit results of §§2–4 do not depend on Phillips.)

Using TRP^(n−1)⊕ε≅nγ, the bundle in this criterion is (n+1)γ. In particular, the Hurwitz–Radon linear vector fields on S^n, together with the position vector, give ρ(n+1) independent odd sections of (n+1)γ restricted to the equator RP^(n−1). Similarly use nγ and ρ(n) sections. Thus exact widths hold for m≤max{2,ρ(n),ρ(n+1)}, including n=3,m=4 and n=7,m=8 (joint rather than individual derivative). A necessary Stiefel–Whitney condition for (1) is that \(\binom{n+1}{j}\) be even for all n+1−m<j≤n−1: otherwise the kernel of a rank-m epimorphism would have a nonzero characteristic class above its rank. For n≡1,2 mod4, j=n−1 excludes m≥3 from this particular construction. That does NOT imply a smaller universal width in those dimensions. The general width frontier remains open.

## 6. Reproduction

The mathematical proof is analytic/topological. The exact integer/rational fixture independently checks the displayed matrix identities, polynomial derivative and Taylor identities, explicit perturbation guards, and the higher-output Clifford pair norm identities over many rational unit points. It does not substitute finite tests for the odd-homotopy or classical submersion theorem. Run `bash replay.sh` (Python standard library only) to check hashes and regenerate the JSON byte-for-byte. No GPU timing, measured throughput, or actual training claim.

## Independent reproduction and scope note

The original manifest was checked and an independent default Python replay reproduced the recorded evidence byte-for-byte, with 437,261 exact controls. These finite checks supplement the proof. The older contrary Leaky-ReLU formula in Li et al. (ICML 2023) was explicitly corrected already by Hwang (NeurIPS 2025), [Corollary 4.16 and Remark 4.17](https://proceedings.neurips.cc/paper_files/paper/2025/file/d6db7eb6245ec0c6e45f445956994143-Paper-Conference.pdf). The new elementary witness covers all n for two outputs; the further exact-width families have the stated Clifford/projective sufficient conditions. Neither general n,m exact width nor practical model acceleration is claimed. The Phillips theorem is an explicit classical input only to the formal bundle characterization.
