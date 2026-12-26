# Uniform growing-Schatten-exponent original-column approximation

This strengthens the [complete finite-p>2 projection/rank-constrained proof](../fixed-high-p/README.md). Let p>=2 be ANY finite real number, possibly varying with the matrix size and requested error, z=p/2, 0<=epsilon<=1/4, and define the exact norm-to-power margin

    Delta=(1+epsilon)^p-1.

Use +infinity for a positive numerator divided by Delta=0. There are ABSOLUTE constants in the following sharp universal column counts, uniformly in n,r,p,epsilon:

    rank-m projection:
        Theta(min{ n^(1-1/z)(r/Delta)^(1/z), 
                   n^(z/(z+1)) r^(1/(z+1)) }),
    rank-at-most-r reconstruction inside the selected original column span:
        Theta(min{ n, n^(1-1/z)(r/Delta)^(1/z) }).

At p=infinity the corresponding universal count is Theta(n) for these tolerances. The p-independent assertion (including the transition between p epsilon small and large) is new here; the earlier result had constants depending on p and formulated the counts using epsilon, valid for fixed p only. The original-column count does not concern free subspace matrix-vector query complexity. No uniform bit/computational complexity as p grows encoded is claimed; the deterministic fixed rational p ordinary-bit guarantees of the preceding proof still apply. The uniform existence proof uses classical derivative-root spectral-cap selection and a new noncommuting word-level bound replacing the earlier product estimate.

## 1. Uniform upper, projection

Use the original Sections 1/2, b=floor(m/2)>=4r: their spectral cap t<=32 T/b and tr R^z <= S+r t^z hold with ABSOLUTE constants in t, prior to raising to power z. Holder gives T<=n^(1-1/z)S^(1/z) for all z>=1. Thus the literal bound is
     
    tr R^z/S <= 1+r/n (C n/m)^z

with C absolute. The greedy power-removal stage is scalar Jensen and co-monotonicity valid for every z>=1 without constant loss. At least half the m columns are available for this stage; as in the main proof obtain

    ratio <= (1-c m/n)(1+r/n (C n/m)^z),                  (U1)

c absolute. To get <=1+Delta, take m an absolute constant times n^(1-1/z)(r/Delta)^(1/z) (if Delta>0), or to get <=1 take m an absolute constant times n^(z/(z+1))r^(1/(z+1)). For the latter, r C^z n^z/m^(z+1) <= c/2 uniformly when the multiplicative constant exceeds an absolute multiple of C and 1/c (z>=1). As before cap at n, and increase to at least 8r. This causes only absolute constant overhead: Delta <(1+epsilon)^(2z) implies n^(1-1/z)(r/Delta)^(1/z)>=r/(1+epsilon)^2, and the second term is always >=r. If n is comparable to r, all columns suffice.

## 2. Uniform rank-r interpolation: bound each noncommuting word before summing

Use the same physical reconstruction ([Sections 3/5 of the fixed high-p proof](../fixed-high-p/README.md)), including (5)-(6) there:

    D diagonal positive tail, S=tr D^z, L=(S/n)^(1/z),
    s=(z-1)/2, W=D^(2s)+L^(2s)I, G=W^(-1/2) H W^(-1/2),
    0<=H<=alpha I, rank H<=r, alpha=O(S/m).

The bound on alpha has an absolute constant (since tr(WD)<=2S uniformly by Holder and t_*=32 tr(WD)/m). Increase it if necessary and set beta=alpha L^(-2s)>=L. Put M0=D+beta I, B0=M0+uG for 0<=u<=1. For z=1 simply tr G<=r alpha (the argument below also has s=0). For z>1 let h=ceil(s).

The previous comparison bounded a product of h graphs separately, and hence concealed constants growing too quickly in z. Instead expand B0^h into its literal noncommuting words in M0 and uG. The word with no G equals M0^h and contributes I to B0^h M0^-h. A word with l>=1 occurrences of G has the form

    u^l M0^a0 W^(-1/2) H W^(-1/2)
          M0^a1 W^(-1/2) H W^(-1/2) ... 
          M0^a_{l-1} W^(-1/2) H W^(-1/2) M0^(a_l-h),

where the nonnegative integer a_j have sum h-l. In particular every a_j<=h-1<=s. For 0<=a<=s, simultaneous scalar spectral calculus for D,W,M0 gives

    ||M0^a W^(-1/2)|| <= 2^a beta^a L^-s,
    ||W^(-1/2) M0^a W^(-1/2)|| <= 2^a beta^a L^(-2s),
    ||W^(-1/2) M0^(a_l-h)|| <= L^-s beta^(a_l-h).

The first two follow by splitting each eigenvalue d at beta: if d<=beta, use d+beta<=2beta and W>=L^(2s); if d>=beta, use d+beta<=2d and W>=d^(2s), with exponent a-s or a-2s nonpositive. The third uses the negative power and M0>=beta I, W>=L^(2s)I. Consecutive factors across H remain in their exact order; no commutation of H with D is used.

Multiplying these scalar bounds for one entire word gives

    norm <= 2^sum_{j<l} a_j * alpha^l L^(-2sl) beta^(sum_j a_j-h)
          = 2^sum_{j<l} a_j * (alpha/(beta L^(2s)))^l
          <= 2^h.

There are exactly 2^h words, hence ||B0^h M0^-h||<=4^h. Applying the same three-lines argument as the original proof to B0^(h w) M0^(-h w), with operator norm bounds 1 and 4^h on the two vertical lines (imaginary powers are unitary), gives the refined estimate

    ||B0^s M0^-s|| <= 4^s, 
    ||B0^s W^(-1/2)|| <= 8^s (beta/L)^s.                 (U2)

Since B0=(D+uG)+beta I commutes with D+uG, compare their (z-1)-powers by scalar monotonicity on the SAME eigenbasis. The trace derivative of the positive path D+uG obeys

    tr[(D+uG)^(z-1) G]
        <= ||B0^s W^(-1/2) H^(1/2)||_F^2
        <= 8^(2s) (beta/L)^(2s) alpha r
        = 8^(z-1) r beta^z.

Integration from 0 to 1 with derivative multiplier z yields

    tr(D+G)^z/S
       <= 1+ z 8^(z-1) r beta^z/S
       <= 1+(C' n/m)^z r/n                             (U3)

with C' absolute, since z<=2^z for z>=1, alpha<=C S/m, and beta<=C S^(1/z)n^(1-1/z)/m. This avoids applying an invalid operator monotonicity principle even for very large p. The physical interpolation construction returns the actual rank-r original-column output, exactly as before. Thus one may take m an absolute constant times n^(1-1/z)(r/Delta)^(1/z) or all columns. The minimum expression is >=r/(1+epsilon)^2, so the spectral-cap requirement m>=4r incurs only an absolute constant factor. The weighted matrix argument yields the correct norm margin Delta throughout the growing-p regime, not just small p epsilon.

## 3. Uniform lower and spectral endpoint

Use the same exact finite-rational block family as preceding Section 4, with N=floor(n/r), N>=4; when N<4 the rank-r example gives Omega(n) uniformly. If m<r there is already a rank-r zero-tail obstruction. Otherwise for n/r within fixed absolute factor of N, (10) of the main proof gives the projection limiting power excess at least

    r/n (n/(2m))^z - 2m/n.

Indeed N>=n/(2r), N-1<=n/r and N-1>=n/(2r) in this range. If m is at most c0 times BOTH n^(1-1/z)(r/Delta)^(1/z) and n^(z/(z+1))r^(1/(z+1)), then the first term dominates Delta and 2m/n by a sufficiently large absolute factor: respective ratios are at least (1/(2c0))^z and 1/(2^z c0^(z+1)), valid all z>=1. When Delta=0 only the second domination is needed. This makes the strict limiting ratio exceed 1+Delta.

For rank constrained, (11) gives excess >= [(N/(m/r))^z-1]/(N-1), which for m<=c0 n is >=(r/(2n))(n/(2m))^z by z>=1 and N/(m/r)>=2. Choosing m<=c0 min(n,n^(1-1/z)(r/Delta)^(1/z)) thus gives strict violation at uniform absolute c0. For zero Delta the increment is strictly positive in this range. Actual finite positive rational tau sufficiently small may depend on p and all parameters; the angle bounds and finite q-counts in the original proof still give uniformity over all candidate outputs at that input. There is no bounded-bit-height claim for this family when p grows.

If p=infinity, use one rank-one flat perturbation block of N=n-r+1 columns plus r-1 independent unit directions; an inaccessible unit direction causes loss diverging relative to tau, and on the big block N/q spectral squared ratio in the small-tau limit requires q>=N/(1+epsilon)^2. For r>=n/2 rank alone suffices. Upper all columns, both models. No dimension- or p-dependent constant is needed. 

The known freely oriented low-rank query paper of Zhang et al. arXiv:2609.35840v2 also distinguishes growing p epsilon, but its rank-r projector is unrestricted by original-column membership. Direct targeted current prior searches used for the predecessor found no same relative original-column high-p count; this uniform companion strengthens precisely the dependence on growing p and on the exact norm-to-power margin. It does not improve the previously cited freely chosen matvec query bounds, the classical spectral-cap technique, or the ordinary MM exponent.

Exact replay below supplements the previous fixtures with literal noncommutative word products and norm comparison in rational integer powers, including large integer powers and nontrivial high/low spectral weights. The analytic strip interpolation and all real p are proved above, not inferred from the finite checks.
