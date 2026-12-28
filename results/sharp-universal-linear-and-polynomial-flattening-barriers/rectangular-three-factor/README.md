# Sharp leading-order rectangular linear-flattening potency and full multi-mode substitution ceiling

**Theorem, 28 December 2026.** The proof and exact fixtures have undergone independent hostile review and byte-identical reproduction. Over complex tensor spaces, an unconditional method barrier (not an actual tensor-rank upper bound). All comparison with the recently published thin-MM additive border-rank lower is explicitly conditional on its cited spectral inputs. No ordinary exponent, arithmetic work, numerical implementation, or hardware claim.

## 0. Results and state of the art

For a complex 3-tensor space with local dimensions a,b,c, a nonzero linear map L to matrices has potency max_T rank L(T) / max_{x,y,z} rank L(x tensor y tensor z). Write Pi(a,b,c) for the supremum over all output matrix dimensions and all L. A rank certificate via that L can give at most ceil(Pi) as an integer lower bound on geometric border rank.

**Theorem A (all rectangular leading constants).** Uniformly for a >= b >= c tending to infinity through c, with no restriction on the ratios,

    Pi(a,b,c) = (1+O(1/c)) min{bc,a+b}.                      (A)

For a>=bc equality Pi=bc is exact. The new upper bounds in the remaining region include

    Pi(a,b,c) <= abc(a+b+c+5)/[(a+1)(b+1)(c+1)]
              <= a+b+c-2                                  (B)

for all positive dimensions, and, for 2<=c<=b<=a<bc, the sharper

    Pi(a,b,c) <= abc/[(a+1)(b+1)(c+1)] *
         [a+b+4+min(c+1,(a^2+b^2-c(a+b)+a+b-2)/(ab-c))].   (C)

In particular Pi<=a+b+2a/b+8. A single explicit tiled Koszul flattening gives the lower in (A). The estimates for fixed small c are bounds, not a complete exact finite characterization.

**Theorem B (full border-substitution/linear-flattening method ceiling).** For local dimensions a,b,c, any finite sequence of dimension deletions using standard border substitution on arbitrary modes, retaining only the usual one-unit border-rank lower contribution per deleted dimension, followed by any linear flattening certificate, cannot establish an integer lower bound greater than a+b+c-2. This also bounds the simultaneous all-three-mode optimization of the latest cited prior. For n x n x n tensors the ceiling is 3n-2, asymptotically attained by Lovitz's explicit 3n-O(n^{3/4}) construction using one-mode substitution and a Koszul flattening. Thus the leading coefficient 3 is optimal for the entire specified multi-mode method, improving the previous general 4n-4 ceiling.

For the ordinary critical thin matrix multiplication tensor with largest leg dimension N^2 and other two N floor(sqrt N), this proves a ceiling N^2+2N floor(sqrt N)-2 = N^2+O(N^{3/2}) for the entire specified method, not just one Koszul flattening. The independently published spectral-substitution lower (authorized GitHub main 7ad32f699b067a7da852be44ae532e51b7dd007c) of N^2+Omega(N^2/log N), conditional on Vassilevska Williams/Li's named 2026 inputs, exceeds that ceiling. This separates the methods even at the additive excess scale. We do not restrict general nonlinear flattenings, border apolarity, or any unrelated lower-bound framework.

Direct primary comparisons:
- Benjamin Lovitz, arXiv:2610.08504v1, *Explicit tensors beyond the linear flattening barrier*, https://arxiv.org/html/2610.08504v1, Theorem 1.2 and Lemmas 4.1/4.2 (balanced potency 2n-2+2/(n+1), spherical fourth-moment method); Theorem 1.1 explicit 3n-11n^{3/4}; Section 1.2 open questions (i) and (iii) explicitly point to methods beyond substitution plus linear flattenings and explicit non-square tensors beyond the linear-flattening barrier. The present theorem determines leading rectangular potency, not the general explicit non-square construction problem.
- Albaraa Mesawi, 17 December 2026, *Barriers for Linear and Kronecker–Koszul Flattenings of 3-Tensors*, https://www.alphaxiv.org/abs/2612.linear-kronecker-koszul-flattenings, Theorem 1.1: Pi(a,b,c)<=min{bc,2abc/(bc+a)} after ordering a largest. Its equal-large-dim special cases already give the leading of (A) when a=b; they do not give (A) for all growing asymmetric dimensions. Corollary 1.3(2), equations (1.5)-(1.6), gives the previous full simultaneous three-factor ceiling 4n-4. The proof states its rectangular result as optimal within its eight-projection LP; the new bound introduces an independent inequality on coupled partial Gram matrices, not a reoptimization of those old constraints. Its Kronecker–Koszul/Young results are outside our claim.
- The underlying Koszul rank bound and wedge construction are classical; Lovitz Lemma 3.1 gives the balanced Vandermonde kernel lemma. Our lower uses rectangular tile aspect and explicitly optimizes the common exterior dimension, rather than claiming that central lemma is new.

Fresh pre/post-proof 28 December arXiv, GitHub, primary gate used Lovitz, Mesawi, their direct full PDF and queries for rectangular linear-flattening potency, unequal dimension and multi-mode substitution ceilings, and normalized partial Gram/purity inequalities. No equal-scope asymptotic rectangular formula or 3n full substitution ceiling was found in that gate. This is not a priority guarantee.

## 1. A coupled Gram inequality

Let sigma be a density matrix on P tensor Q tensor E (arbitrary mixed state); dim E=d, dim P=dim Q=r. Assume sigma_P=I/r=sigma_Q, where the subscript denotes the partial trace onto that factor. Let sigma_PE and sigma_QE denote the two overlapping reduced matrices, and view X=sigma_PE tensor I_Q and Y=sigma_QE tensor I_P on the same three factors, with explicit coordinate permutations as necessary. Then

    ||X+Y||_operator <= (d+1)/r,
    tr(sigma_PE^2)+tr(sigma_QE^2) <= (d+1)/r.                (1)

Proof in elementary complex matrix form. Factor sigma_PE=UU* and sigma_QE=VV*. Partition each rectangular factor into d row-blocks indexed by E, U_e:P rows and V_e:Q rows, with any column spaces I,J. The marginal identities are sum_e U_e U_e* = I_P/r and sum_e V_e V_e* = I_Q/r.

Lift U to a matrix Uhat from I tensor Q to P tensor E tensor Q: a column u_i is tensored with the untouched Q-input. Lift V to Vhat from P tensor J to P tensor E tensor Q. Then X=Uhat Uhat*, Y=Vhat Vhat*. Each U_e U_e* <= I/r, so Uhat* Uhat=(sum_e U_e* U_e) tensor I_Q <= d I/r, and the same holds for Vhat* Vhat.

The cross Uhat* Vhat is exactly sum_e U_e* tensor V_e, with row indices (i,q) and column indices (p,j). Its norm is <=1/r, as can be checked without any entrywise estimate: factor it through the direct sum of d copies of I tensor J. The column map sends x to the list (U_e* tensor I_J)x; its squared norm is ||sum_e U_e U_e*||=1/r. The row map sends a list (y_e) to sum_e (I_I tensor V_e)y_e; its squared norm is ||sum_e V_e V_e*||=1/r. The product is the stated cross map. This argument respects complex adjoints.

The Gram matrix of [Uhat Vhat] has diagonal blocks with norm <=d/r and off-diagonal blocks with norm <=1/r. Its quadratic form at (x,y) is at most (d/r)(||x||²+||y||²)+(2/r)||x||||y|| <= ((d+1)/r)(||x||²+||y||²). Its largest eigenvalue equals that of X+Y. Finally tr(sigma X)=tr(sigma_PE²) and similarly for Y; take the trace of sigma against the operator bound. This proves (1).

The same proof with arbitrary marginal largest eigenvalues mu_P,mu_Q gives the upper d max(mu_P,mu_Q)+sqrt(mu_P mu_Q). We use only the exactly normalized case. This is a joint restriction absent from a separate purity bound on each overlapping factor.

## 2. Normalize an arbitrary flattening (Lovitz's determinant argument)

Credit Lovitz Lemma 4.1. Fix L, rho=max pure image rank, and r=max all image ranks. Compress matrix outputs by row and column projections to an r x r submatrix invertible at some tensor T0. Write M_{ijk} for the coefficients of a candidate map in this compressed format. Impose sum ||M_{ijk}||_F²<=r and the condition rank(sum x_i y_j z_k M_{ijk})<=rho for every x,y,z. This set is compact and nonempty with a positive maximum of |det(sum (T0)_{ijk} M_{ijk})|, because the compressed original map may be rescaled to fit the norm ball. Choose a maximizer.

H=sum M_{ijk}M_{ijk}* and K=sum M_{ijk}*M_{ijk} are positive definite by invertibility at T0. Replacing the matrices by H^{-1/2}M_{ijk} respects the pure rank cap and makes the total squared Frobenius norm exactly r. Maximality implies det H>=1; AM-GM and tr H<=r imply det H<=1 and equality forces H=I_r. Right multiplication by K^{-1/2} gives K=I_r by the same reasoning, applied to the original maximizer. The resulting coefficient tensor V, with factors P,Q,A,B,C of dimensions r,r,a,b,c respectively, has squared norm r and normalized pure-state marginals on P,Q equal to I/r (one may get the transpose for Q; it is still I/r). This replaces L for the purpose of bounding the same r/rho and does not assume the initial map was balanced.

## 3. Fourth moments and the new rectangular upper

Take independent unit-sphere vectors x,y,z over C in dimensions a,b,c, and M=sum x_i y_j z_k M_{ijk}. Write F for Frobenius norm and Schatten-4 for the fourth matrix norm. First moment of xx* is I/a, so E||M||_F²=r/(abc).

For transparency, recall Lovitz's fourth-moment identities in arbitrary dimensions. Put w=V tensor conjugate(V). For each local factor D of dimension d_D write Omega_D=sum e_i tensor e_i, J_D=Omega_D Omega_D* (on the two copies). For subsets S use J_S=product J_D (other factors identity), and brackets <J_S>=w*J_S w. In coordinates, <J_S> = ||V_S V_S*||_F² = r² tr(sigma_S²), where V_S is the flattening across S and its complement and sigma=|V><V|/r; hence <J_S>=<J_{S^c}>. In particular <J_P>=<J_Q>=r.

For a complex uniform unit vector u in dimension d, E[(conjugate(u) tensor u)(conjugate(u) tensor u)*]=(I+J_D)/(d(d+1)). This follows from the usual complex-sphere fourth moment (two Kronecker pairings); apply separately in A,B,C. Expanding the norm ||M||_4^4 by contractions, its numerator after the three moment denominators is

    Lambda = <J_P (I+J_A)(I+J_B)(I+J_C)>,
    E||M||_4^4 = Lambda/[abc(a+1)(b+1)(c+1)].                (2)

The complementary-subset identity groups empty/triple terms into 2r and single/double terms into r y_A+r y_B+r y_C, with

    y_D = (<J_P J_D> + <J_Q J_D>)/r.

Apply (1) to the reduced density matrix on P,Q,D (possibly mixed). It gives the new inequalities y_D <= d_D+1. Therefore Lambda <= r(a+b+c+5). For every x,y,z, rank M<=rho, so Cauchy-Schwarz for its squared singular values and then for expectations yields (E||M||_F²)^2 <= E||M||_F^4 <=rho E||M||_4^4. Substituting proves the first inequality of (B).

Let S=a+b+c>=3. The elementary symmetric bounds from AM-GM give (1+1/a)(1+1/b)(1+1/c)>= (1+3/S)^3. Indeed sum reciprocals>=9/S, sum pair reciprocals=S/(abc)>=27/S², triple reciprocal>=27/S³. Finally

    (S-2)(1+3/S)^3 - (S+5)
       = (S-3)(2S²+15S+18)/S³ >=0.

So the first bound of (B) is <=S-2, as claimed, including dimensions equal to one.

For the sharper bound (C), use also Lovitz's positive commuting product, now with actual unequal dimensions:
    <(J_P+J_Q)(a I-J_A)(b I-J_B)(c I-J_C)> >=0.
By complement symmetry its expansion divided by r is
    (bc-a)y_A + (ac-b)y_B + (ab-c)y_C <= 2(abc-1).         (3)

When 2<=c<=b<=a<bc all three coefficients are positive and in increasing order. Since y_A<=a+1 and y_B<=b+1, the inequality for the largest coefficient gives
    y_A+y_B+y_C <= a+b+2
       + [2(abc-1)-(bc-a)(a+1)-(ac-b)(b+1)]/(ab-c).
The numerator is a²+b²-c(a+b)+a+b-2>=0. We also independently have y_D<=d_D+1, so the final fraction can be replaced by its minimum with c+1. Then (2) and the same Cauchy argument prove (C).

For 2<=c<=b<=a<bc we have ab-c>=ab/2. Omitting negative terms in the numerator shows the fraction <=2(a/b+b/a+1/a+1/b)<=2a/b+4. Thus Pi<=a+b+2a/b+8. And trivially Pi<=bc, since every tensor is a sum of at most bc rank-one tensors by expanding the two smaller modes. If a>=bc, an ordinary flattening reaches bc and this is exact. Otherwise 2a/b+8<=6(a+b)/c (using c<=b and b>=2). This proves Pi<=(1+6/c)min(bc,a+b) throughout c>=2.

The new upper methods can be combined with Mesawi's independent harmonic-mean bound by taking their minimum. In particular for fixed asymmetric ratios a/b>1 with all local dimensions proportional and large, the new leading constant a+b is strictly below Mesawi's 2a. Near a much larger than b,c but below bc, improvement approaches a factor of two. At equal a=b=c=n, (C) reduces exactly to Lovitz's 2n²/(n+1); we claim no improvement there.

## 4. Explicit sharp-leading Koszul lower for every growing rectangle

This is a linear-flattening potency construction, not a claim about the maximal border rank itself.

For positive integers a0,b0 and h=a0+b0-1, choose h vectors u_i in an a0-dimensional space U, and h vectors v_i in a b0-dimensional space W, such that every subset of a0 of the u_i, and of b0 of the v_i, is independent. For instance use Vandermonde columns at h distinct complex numbers. Let the third factor have basis e_i of dimension h and let T0=sum_{i=1}^h e_i tensor u_i tensor v_i. Put p=a0-1 and use the Koszul map along e:
    K_p: Lambda^p E tensor W* -> Lambda^{p+1} E tensor U,
    K_p(f)=sum_i (e_i wedge -) tensor [v_i contraction then u_i].
For each (p+1)-subset J of [h], the kernel equation of a vector with components f_I in W* reads sum_{i in J} (+/-) u_i v_i(f_{J minus i})=0. By independence of those a0 u_i, each contraction is zero. For any p-subset I this gives v_i(f_I)=0 for all i not in I, exactly b0 independent v_i. Hence f_I=0 and the map is injective. Its two dimensions coincide because b0 binom(h,p)=a0 binom(h,p+1). On a pure tensor its rank is at most binom(h-1,p) (basis with the wedge vector first). Therefore its potency witnessed by T0 is h.

Take g copies of this block on disjoint first and second spaces (a0 and b0 columns) with the common h-dimensional third space. The Koszul matrix is block diagonal across the two other modes, giving potency g h, and zero-pad unused coordinates. The original C dimension may be larger than h: precompose the Koszul map with the fixed projection onto the h-dimensional subspace, which cannot increase the pure rank bound and preserves the witness.

For a>=b>=c>=2 with a<bc choose
    g=min(b, ceil((a+b)/c)), a0=floor(a/g), b0=floor(b/g).
If ceil((a+b)/c)<=b then a0,b0>=1 and h<=c-1, and g h>=a+b-3g >=(1-5/c)(a+b) (since a+b>=2c). If the ceiling exceeds b, then a+b>bc, so (c-1)b<a<cb and g=b, b0=1, a0=c-1. Thus h=c-1 and g h=bc-b. In both cases Pi>=(1-5/c)min(bc,a+b), together with the trivial equality for a>=bc. Combined with Section 3, this proves all growing rectangular formats' leading potency (A). This does not resolve the finite exact parity gaps in the cited priors.

## 5. All-mode substitution ceiling

The standard border substitution lower contribution (credit Landsberg–Michałek/Lovitz Lemma 2.4) for a concise mode of dimension d restricted to q dimensions is d-q plus a uniform lower bound on the resulting tensors. Along any finite recursive sequence on any modes, denote final dimensions a',b',c'. Each individual charged deleted dimension is at most the actual dimension decrease. Discarding any nonconcise dimensions gives no further charge. Hence the total contribution charged by standard substitutions is at most (a-a')+(b-b')+(c-c'). The final linear-flatten certificate is at most ceil Pi(a',b',c')<=a'+b'+c'-2 by (B). This telescopes to a+b+c-2. The same arithmetic applies to any branching certificate using the substitution inequality (at least one lower-bound restriction of the prescribed dimension must be handled; every leaf has this ceiling). Combining several lower bounds by taking the maximum cannot increase the ceiling. This is precisely the specified class, not an arbitrary polynomial or nonlinear method, nor a tensor-rank upper bound.

For equal n the asymptotic leading ceiling 3n is attained by Lovitz Theorem 1.1, so extending substitution to all modes cannot improve its leading coefficient. In particular the 4n-4 three-mode combined ceiling in Mesawi Corollary 1.3(2) is reduced to 3n-2, and the rectangular critical MM application in Section 0 follows.

Optional general-order moment corollary: the argument in Sections 1–3 also gives, for any fixed k-tensor space of dimensions d_1,...,d_k and D=product d_i, the universal linear potency bound
    D/[2 product_i(d_i+1)] *
      sum_{S subset [k]} [ min(product_{i in S}d_i, product_{i notin S}d_i) + 1 ].
Indeed complement symmetry groups the fourth-moment numerator into half the sum of coupled purities over all subsets, and apply (1) to any grouped subset (its dimension is the product), choosing the smaller of it and its complement. No optimality claim in order k>3.

## Reproduction

Run bash replay.sh. The exact standard-library fixture checks complex rational lifted cross-map identities and positive semidefinite certificates, normalized tensor marginal purities and explicit Wick-moment expansion, rectangular Koszul tile inverses modulo good primes (nonzero integral minors), and integer rational aspect-ratio ledgers. These checks complement but do not replace the proof. No measured hardware or random approximation claims.
