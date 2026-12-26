# Complete uniform small-exponent Schatten column projection frontier

December 26, 2026. This closes the missing uniform small-p projection half of the original-column sample complexity, complementary to the earlier independently audited fixed-p fractional projection theorem and uniform high-p rank-constrained/projection results. For ANY real 0<p<=2 (may tend to zero with dimension or accuracy), z=p/2, n original columns, rank target 1<=r<=n, and 0<=epsilon<=1/4, the minimum universal number of actual columns for unrestricted orthogonal projection P_C A with (1+epsilon) relative Schatten-p quasi-norm error is

    Theta(min{r epsilon^(-z), r^(1/(1+z)) n^(z/(1+z))}),          (U)

with ABSOLUTE constants, not p-dependent. At epsilon=0 use the second term. The output rank can be the column count, not limited to r. This is equivalent up to absolute constants to using the exact norm-to-power margin Delta=(1+epsilon)^p−1 via epsilon comparable to Delta/z. It completes the uniform original-column relative frontier for all 0<p<=infinity when combined with the separately audited high-p and uniform rank-constrained results. The constructive algorithm is deterministic polynomial time in ordinary arithmetic, and actual ordinary polynomial bit work for fixed rational p>0, including the zero-target projection threshold; no complexity uniform in varying encoded p, no hardware or ordinary dense MM exponent claim.

The new uniform proof is not the previous fixed-p matrix-Jensen argument with constants allowed to grow as p decreases. It uses the actual expected Schur characteristic polynomial, isolates the positive leading-label amplification by Leibniz's formula, and debits the power removed by each derivative of the tail polynomial using a new fractional logarithmic derivative estimate. This gives the extra factor z at p↓0. The finite exact-target proof also removes the old z^-1/(1+z) factor. Standard volume sampling and elementary polynomial identities are credited.

## 1. Mean Schur determinant and separate leading-label correction

Let K=A*A with eigenvalues lambda sorted descending, a_i=lambda_{r+i} the tail eigenvalues, s=n−r, S=sum_i a_i^z>0. If rank K<=m, choose a rank basis and stop. Otherwise take m=r+ell with 1<=ell<s and rank of tail >ell. The fixed-size volume law, R_I=K-K[:,I]K[I,I]^dagger K[I,:], satisfies exactly (the [fixed fractional projection proof, Section 4](../../fractional-schatten-column-and-inverse-selection-frontiers/column-projection/README.md)):

    E det(I+t R_I) = [sum_j binom(m+j,m)e_{m+j}(lambda)t^j]/e_m(lambda).

This counts all actual Schur principal minors; singular-volume subsets contribute zero coefficients because larger PSD principal blocks containing them are singular. For t>=0, every coefficient ratio e_{m+j}/e_m is nondecreasing in each leading lambda_i, since it is a product of consecutive Newton ratios e_{h+1}/e_h; monotonicity follows by the unnormalized Newton inequality as in the previous proof. Increasing the top r eigenvalues to infinity therefore upper bounds this polynomial pointwise by

    g(t)= [sum_j binom(m+j,m)e_{ell+j}(a)t^j]/e_ell(a)
        = (d/dt)^m [t^r f(t)] / (m! e_ell(a)),
    f(t)=prod_i(1+t a_i).

Define the normalized derivatives

    f_j(t)=f^(j)(t)/f^(j)(0),    j=0,...,ell,
    g0=f_ell.

Omit zero a_i, if any; all roots of these derivatives are negative real by Rolle (deg>0 at j<=ell). Write f_j(t)=prod_i(1+t b_{ji}) with b_{ji}>0, T_j=sum b_{ji}, S_j=sum b_{ji}^z. Let T_b=T_ell. Interlacing of each derivative with its parent gives b_{j+1,i}<=b_{ji} in decreasing order, hence for every j<=ell, T_j>=T_b>0 and S_j<=S. This uses sorted reciprocal negative roots, not an independence statement.

Leibniz on d^m(t^r f), with i=r−number of derivatives on t^r, gives

    g(t)/g0(t)
       = sum_{i=0}^r binom(r,i) [ell!/(ell+i)!] t^i
                         f^(ell+i)(t)/f^(ell)(t).
    
Terms beyond the polynomial degree vanish. Since f^(ell+i)/f^(ell) equals i! times the i-th elementary symmetric polynomial of the b_{ell,h}/(1+t b_{ell,h}), it is <=(sum_h b_{ell,h}/(1+t b_{ell,h}))^i <= T_b^i. Also ell!/(ell+i)!<=(ell+1)^(-i). Thus

    g(t)/g0(t) <= (1+t T_b/(ell+1))^r.                       (1)

The normalized logarithmic correction from the top r labels is bounded by the power r(T_b/(ell+1))^z, as shown below. This alone is not sufficient; the removed tail must be debited.

## 2. Two uniform lower bounds for the tail-only log loss

The exact one-derivative logarithmic loss for j<ell is

    log[f_j(t)/f_{j+1}(t)]
       = log [T_j / sum_i b_{ji}/(1+t b_{ji})],      t>=0.   (2)

It is nonnegative. Let c_z=int_0^infty log(1+t)t^(-1-z) dt = pi/(z sin(pi z)) for 0<z<1. The normalized integral of log(1+t x) is x^z. Log Jensen on the actual random Schur determinant gives

    E tr R_I^z <= (1/c_z) int_0^infty log g(t) t^(-1-z) dt. (3)

All terms are integrable (log near zero O(t), growth O(log t)); no need g to be matrix expectation. Since f_0=f has normalized integral S, the amplification (1) and the tail losses (2) give an upper on the error excess above S.

First, the scalar function b/(1+t b) is concave in b>=0, so its sum over at most s entries is <=T_j/(1+t T_j/s). This is also valid when pad zeros to length s. Thus (2) is >=log(1+t T_j/s)>=log(1+t T_b/s). Each derivative's normalized log loss is at least (T_b/s)^z. By adding ell losses and (1),

    E tr R_I^z <= S + r (T_b/(ell+1))^z − ell (T_b/s)^z.    (4)

Consequently the finite exact target holds with strict margin once ell^(1+z)>=C r s^z (absolute C); e.g. C=2 makes the positive term at most half the negative one. This statement remains uniform as z tends to zero. If m exhausts the column rank use the exact basis case.

Second, for each b>=0 and t>0 use

    b/(1+t b) <= b^z t^(z−1),

because x^(1−z)<=1+x on x>=0. Thus the loss in (2), already known nonnegative, is at least

    log(T_j/S_j)+(1−z)log t
          >= log(T_b/S)+(1−z)log t.

Put t0=(T_b/S)^(1/(1−z)). The loss is at least (1−z) log_+(t t0), and its normalized integral equals at least

    (1−z) t0^z/(z^2 c_z)
        = ((1−z) sin(pi z)/(pi z)) (T_b/S)^(z/(1−z)).

For 0<z<=1/2 the coefficient is >=1/pi (sin(pi z)>=2z on that interval). Importantly this lower is independent of tail dimension or its rank distribution. Combining ell such losses and (1), and putting x=T_b^z/S, yields

    E tr R_I^z/S <= 1 + (r/ell^z) x − c ell x^(1/(1−z)),   (5)

where c=1/pi. Maximize the last two terms over x>=0. For a=r/ell^z, the critical point (if a>0) has x=[(1−z)a/(c ell)]^((1−z)/z); the maximum equals z a x. Therefore, for an ABSOLUTE C>=max(1,1/c), 

    E tr R_I^z/S <= 1 + z (C r/ell)^(1/z),                 (6)

uniform in 0<z<=1/2. This is the desired factor z and the sharp small-exponent power of the oversampling. Since Delta>=2z log(1+epsilon)>=c' z epsilon, ell>=C' r epsilon^(-z) with absolute multiplicative C' (chosen sufficiently larger than C) proves the relative norm bound with slack.

For 1/2<=z<1 use the [fixed fractional projection proof, Section 2, matrix-Jensen bound (6)](../../fractional-schatten-column-and-inverse-selection-frontiers/column-projection/README.md), correction a L^(1−z)−zL, a=r/ell. Its maximum is z^(2−1/z)(1−z)^((1−z)/z) a^(1/z)<=a^(1/z)<=2z a^(1/z), since z>=1/2. Thus the same absolute-constant oversampling works there. At z=1 the exact matrix trace formula gives ratio<=1+r/ell; the zero-target finite threshold follows also from (4) by continuity in z→1 (all finite positive root powers and sample distributions continuous on the finite matrices) or directly by the trace coefficient. Taking the better relative-count and finite exact-target branches, plus r and cap at n, proves upper (U). The addition of r only changes absolute constants.

## 3. Uniform sharp lower, including vanishing p

Use r independent rational flat-tail blocks A_N=ww^T+tau(I−ww^T), w=ones/sqrt N, positive rational tau→0, and zero-pad to n columns (the [fixed fractional lower block proof](../../fractional-schatten-column-and-inverse-selection-frontiers/column-projection/README.md), all possible selected index sets). Let q=m/r>=1. If any block misses all original columns its unit leading singular value remains, and relative power diverges as tau→0 at the fixed p>0. Otherwise the exact block Schur spectrum and convexity on selected counts give limiting projection power ratio at least

    1 + [(N/q)^z-q]/(N−1).

Uniformly now choose N=ceil(2 q^(1+1/z)), not a factor exponential in 1/z. Since N/q>=2 q^(1/z), (N/q)^z−q>=q(2^z−1)>=q z ln2. With N−1<2 q^(1+1/z), the excess is >=(ln2/2) z q^(-1/z), absolute constants for all 0<z<=1. If m is at most c r^(1/(1+z)) n^(z/(1+z)) for sufficiently small absolute c, then N<=n/r and r blocks fit (ceil overhead absorbed; when this threshold is comparable to r the rank-r example alone suffices). This uses (q/c)^((1+z)/z)<=n/r and exponent >=2. If also m<=c r epsilon^(-z), the excess strictly exceeds Delta<=C z epsilon by the uniform upper scalar exponential bound. For epsilon=0 only fit and strict positive excess matter. At every fixed actual p>0, choose one sufficiently small positive rational tau for all finitely many q-counts and subsets. No bounded entry-height as p→0 is asserted. For m<r the zero-tail rank-r example suffices. This proves matching absolute-order lower (U), not just an asymptotic fixed-p lower.

## 4. Deterministic exact polynomial-height selection and prior

Use the original polynomial log-det root risk potential, with conditional volume distributions computed from literal Schur residuals on the remaining original column indices. At each prefix the parent mean polynomial is the weighted combination of child polynomials. Log concavity and positive integration give an eligible child of no larger potential, since each root risk equals this normalized integral. All original conditional mean polynomials are real-rooted by the derivative formula (not by Jensen applied to their coefficients); the leaf potential is the actual Schatten power. This supplies a deterministic selection for the regime where (4)-(6) use mean polynomial. For z>=1/2 relative branch choose the original conditional matrix-Jensen potential. For fixed rational p the ordinary rational characteristic coefficients and isolation of nonnegative reciprocal roots give polynomial-bit evaluation and comparison with additive slack as in the [fixed fractional projection proof](../../fractional-schatten-column-and-inverse-selection-frontiers/column-projection/README.md). At zero target (4) has strict margin at least (ell/2)(T_b/s)^z, for which a polynomial-bit positive lower bound follows from min positive tail eigenvalue (all derivative reciprocal roots >=min positive a_i by interlacing, and T_b>0 if rank>m). Exact ordinary rank decisions handle the trivial branch. No iterative unbounded rational expression or precision uniform in an arbitrarily represented p is necessary.

Fresh targeted December 26 2026 arXiv/GitHub/2025–26 search on uniform Schatten quasi-norm original column projection, fractional volume-sampled Schur and reciprocal derivative roots, and current CSSP results found no same scope; direct Cai-Xu-Xu arXiv:2303.07984v2 relative-error question outside fixed-size spectral root bound, classical Guruswami-Sinop 1104.1732v4 Froben, Chen-Epperly-Tropp-Webber CPAM2025 trace, Cortinovis-Kressner 2412.13992v2 adaptive pivoting, Damle 2607.13532v1, Ipsen-Saibaba 2511.02740v2 selected-matrix optimization and 2607.13823v2 volume submodularity, Zhang et al 2609.35840v2 freely oriented matrix-vector rank projector, entrywise L_p studies all distinct or credited. The original expected-polynomial identity and log-Jensen potential are preserved; the new part is the precise leading-label derivative split and tail-only fractional log decrement, uniform as p tends to zero. The analytic proof is independent of its exact finite polynomial controls.

Exact controls check the literal normalized derivative coefficient identity, leading-label split, rational t evaluation, monotone derivative root-bank barriers via certified algebraic isolations in small cases, and exact block threshold inequalities on rational/integer-power specializations. No empirical approximation is the proof.
