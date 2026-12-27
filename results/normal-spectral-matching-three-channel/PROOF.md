# Operator-norm witness for normal eigenvalue matching

The claim to test is a strict lower bound of **1.0374128**. This is a formula for a finite pair and a computer-assisted proof. No dense array of the stated dimension is needed. The two programs verify inequalities. The analytic steps below need independent review.

Extract and run from this directory using Python 3.9+ with the standard library.

```sh
python3 -IBS check.py 3
python3 -IBS size.py
```

The optional integer specifies parallel workers. Check the data independently by evaluating the matrix E below, or derive your own positivity test. A returned PASS alone cannot establish the passage to finite matrices.

## 1. Spectra

Let D denote the minimum over bijections of the maximum eigenvalue distance, counting multiplicities. Write the norm for the largest singular value. Use exact decimals

```math
a=0.482659758755,\quad l=0.109894297538,\quad X=3a,\quad Y=X-0.958,\quad b=a+l,\quad c=a-l.
```

Let $H_A=\mathrm{diag}(a,l,Y)$, $H_B=\mathrm{diag}(-a,-l,X)$, $P=\mathrm{diag}(0,0,1)$. On three-component cells indexed by integers let $Z$ be multiplication by $2j$. Use $A_0=Z+P+iT H_A$, $B=Z+I+iT H_B$, where $T$ is specified below. Restrict the domain of $A_0$ to label 1 in cells $0,\ldots,N$, label 2 in $1,\ldots,N-1$, and label 3 in $0,\ldots,N-1$. The range for B has all three labels in cells $0,\ldots,N-1$.

Both orders are $3N$. For any unitary Q between them the pair $QA_0Q^*,B$ is normal. The $N+1$ first labels in the domain cannot avoid the $2N$ first and third labels in the range. Every such pair differs by an odd real integer and by $2aT$ in absolute imaginary part. Hence $D^2\ge 1+4a^2T^2$.

## 2. Local test

Use Fourier series $\sum v_j e^{ijt}$, so $Z=-2i\partial_t$. We specify unitary loops $U(y,t)$ on $0\le t\le2\pi$, with slow position y. The required estimate is

```math
\|2iU_t+UP-U+iT(UH_A-H_BU)\|\le T.\tag{1}
```

Take $s\ge0$, $s^2+d^2=1$, $q=Tt/2$. On the first half let $0\le x\le1$, $f=2\arctan x$, $C=\cos f$, $S=\sin f$, and set

```math
V=\begin{pmatrix}sC&-S+i d C&0\\S+i d C&sC&0\\0&0&1\end{pmatrix},
\quad W=\begin{pmatrix}0&0&z_1\\0&0&z_2\\-z_1&-z_2&0\end{pmatrix},
\quad L=2(I-W)^{-1}-I.
```

Put $U=LV\,\mathrm{diag}(e^{-it/2},e^{-it/2},1)$. Both factors L and V are unitary by direct multiplication. In points.txt the header is 2048 and 958000, giving the number n of equal x cells and the offset scaled by a million. Divide the eight integers per row by $10^{10}$. The first four are the left and right two-vectors of a linear function $z_0$. The next two are the endpoint values of a linear clock $t_0$, and the final two those of $t_1$. Use the indicated row's own derivative even at shared nodes. Set

```math
h=\min(1,(1-s)/0.003),\qquad z=(1-h)z_0,\qquad \tau=(1-h)t_0+h t_1,\qquad q(x)=\int_0^x\tau(u)du.
```

Each clock has endpoint sum 169324952979644 in file units. Put $T=169324952979644/(2048\cdot10^{10}\pi)$. Thus $q(1)=\pi T/2$ independently of h. The clock may jump but its integral is strictly increasing. The phase derivative cancels $UP-U$. Multiplying (1) by $\tau/T$ and removing the phase gives the equivalent test

```math
\|E\|\le\tau,\qquad E=(LV)_x+\tau(LVH_A-H_BL V).\tag{2}
```

### Arithmetic at endpoints

For each cell let m' be the ceiling of the maximum absolute slope of its two clocks. Round $(80+6m')/(8n^2)$ upward to a multiple of $10^{-10}$, giving the charge e. At each endpoint require $r=\tau-e>0$ and strict positivity of $r^2I-EE^*$. This is checked simultaneously for all $h\in[0,1]$ in the central region $s=1-0.003h$.

To reconstruct check.py, let $D_0=10^{10}$, $H=10^{12}$, $c_0=D_0^2(1+\|z\|^2)$, $R=n^2+i^2$ at node index i. Multiply both E and r by the positive factor $1000 R^2 c_0^2 H D_0$. Compute the derivative by the quotient rule on L and $f_x=2n^2/R$ on V. Store real and imaginary terms in the basis $1,i_{\rm imag}(1000d)$ with square of the second basis vector equal to $(1000-3h)^2-10^6$. Only the central region uses this substitution. It includes both signs of d by conjugation.

Counting d as degree one, the scaled E has degree at most six. The Cayley numerator and denominator each have degree two, their derivative quotient numerator degree at most four, V degree one and the clock degree one. The Gram eigenvalues are real. The three elementary symmetric functions of them have degree at most 12, 24, 36 after eliminating even powers of d. They are independent of its sign. If all are positive then $\det(uI+G)>0$ for $u\ge0$, excluding any nonpositive eigenvalue of G.

For degree k use forward differences at integers 0 through k to reconstruct $k!$ times the polynomial in the power basis. Outside the interval the evaluations are formal. Check also at 37. In Horner evaluation on $[0,1]$, a lower bound w propagates to $a+\min(0,w)$ at coefficient a. If needed subdivide via $h=u/2$ and $h=(1+u)/2$, clearing $2^k$. The recorded result is 12,288 positive polynomial tests. This includes both sides of every cell.

### Interpolation and continuation

To bound interpolation error in x, apply the endpoint test in equivalent moving coordinates by multiplying E on the left by $L^T$ and on the right by $V^*$. This gives $A+\tau B_1$ where

```math
A=pJ+2R_0^TW_xR_0,\quad B_1=VH_AV^*-L^TH_BL,\quad R_0=(I-W)^{-1},\quad p=2/(1+x^2),\quad J=V_f V^*.
```

The top block of J is $`\left(\begin{smallmatrix}id&-s\\s&-id\end{smallmatrix}\right)`$ and the remaining entries vanish. Since $W$ is skew and affine on a cell with $\|W_x\|\le1/5$, differentiating the inverse gives bounds $1,0.2,0.08$ on $R_0,R_0',R_0''$. Thus $\|L'\|\le0.4,\|L''\|\le0.16$. Bounds on p and its first two derivatives are 2, 2, 4. In the upper block of $H_A$ subtract the scalar part, leaving norm $c/2$. One and two commutators with $pJ$ bound the derivatives of $VH_AV^*$ by $2c,10c$. As $c<0.375$ and $X<1.45$ one obtains

```math
\|A''\|\le4.096,\qquad \|B_1'\|<2,\qquad \|B_1''\|<4.7.
```

Since $1/2<\tau<12$, the second derivative bound $80+6m'$ follows. Linear interpolation costs at most this bound divided by $8n^2$, by scalar projection onto unit vectors. The endpoint charge pays that cost by convexity of the norm. Derivative jumps at cell boundaries only require the estimates almost everywhere.

On the return half use first-half values at $2\pi-t$, replacing f by $\pi-f$ and L by $D_1LD_1$, $D_1=\mathrm{diag}(1,-1,1)$. In moving coordinates the skew part becomes $-D_1\bar A D_1$ and the Hermitian part $D_1\bar B_1D_1$. This is the transpose of the sum up to conjugation by $D_1$. The second coordinate of $z_0$ vanishes at both ends, and the half phase cancels the sign change of the top block of V. This gives a continuous periodic loop.

For $s\le0.997$, h is fixed at 1 and L is identity. The normalized top norm is $\sqrt{b^2+f_q^2}+cs|\cos f|$. Indeed the traceless Hermitian part has eigenvalues $\pm cs|\cos f|$, anticommutes with J, and $J^2=-I$ on that block. Squaring the singular-value problem gives the stated norm. It decreases with s decreasing. The last entry has modulus 0.958. At $s=0$ interpolate the whole phase to $t/2$. The linear speed $1/T$ is admissible since $T>2$ and $b<0.6$, and convexity in speed suffices.

## 3. A finite pair

Use five successive y intervals of length $1/5$ on $[0,1]$. First take $s=0,d=-1,f=t/2$, then interpolate linearly in y to the prescribed phase. On the middle fifth take $(s,d)=(\sin\alpha,-\cos\alpha)$ with $\alpha=\pi(5y-2)$. On the fourth fifth at $s=0,d=1$ interpolate back to linear phase. Hold there on the last fifth. Extend both plateaus outside. The left and right endpoint top blocks of U are respectively

```math
\begin{pmatrix}0&-ie^{-it}\\-i&0\end{pmatrix},\qquad
\begin{pmatrix}0&i\\ie^{-it}&0\end{pmatrix}.
```

The final entry is one. Mode $-1$ sends cell j to $j-1$. Hence label 2 loses the leftmost input and label 1 gains the rightmost. This explains the index sets in Section 1.

The loop has Lipschitz bounds 5 in t by (1), $2<T<3$, $\|H_A\|+\|H_B\|<2$, and $10^6$ in y as follows. On the central interval s and d vary at speed below 20 and h below 7000. The integrated first-half clock varies at speed at most $12\cdot7000$, so the inverse x varies at speed at most twice that since $\tau>1/2$. The phase varies at most twice as fast as x. The Cayley term costs at most $2(7000+0.2\cdot2\cdot12\cdot7000)$ using $\|z_0\|\le1/5$. The outer phase blends cost at most $5\pi$. These piecewise bounds glue by continuity.

Take $N=10^{190}$, $m=10^{32}$, $J=10^{16}=\sqrt m$ and $L_w=10^{50}$. Average U in t by the normalized Fejér kernel with Fourier multipliers $(1-|k|/m)_+$. Add $e^{-it}\widehat U_{-1}(y)/m$ to restore mode $-1$. Denote the result by F. For its Fourier coefficients $F_k$, define Q' by sending cell j to $j+k$ with matrix $F_k(j/N)$, summing over k. On the plateaus F equals U. Since all other cells are more than m from the relevant boundary, the declared domain maps into the declared range and the complement maps into the complement. Use the finite restriction, put $G=Q'^*Q'$, and define $Q=Q'G^{-1/2}$ using the positive inverse square root. This specifies the pair without any eigensolver convention.

### Analytic budgets for size.py

The Fejér kernel $\sin^2(mt/2)/(m\sin^2(t/2))$ with measure $dt/(2\pi)$ on $[-\pi,\pi]$ has second moment at most $\pi^2/m$ by $|\sin(t/2)|\ge |t|/\pi$. Its mean absolute distance is below $4/J$. Thus $\|F-U\|\le e=60/J$ including restoration. The three pointwise bounds for $F^*F-I$, its t derivative and the excess in (1) are

```math
3e,\qquad 12(e+30/J)+8/m,\qquad 12/m.
```

Indeed, for the derivative subtract $U^*U_t+U_t^*U=0$ inside the average at each integration point. The remaining factors include F minus that shifted U, with mean norm at most $e+20/J$, multiplied by derivatives bounded by 5. The restoration derivative costs at most $4/m$ since $\|F\|\le2$. For (1), averaging preserves the bound by linearity and positivity. The restored term costs at most $(2+1+3\cdot2)/m$.

On any input window of $L_w$ cells, including necessary neighboring cells, freeze all y arguments at the left edge. Each coefficient changes by at most $\omega=10^7(L_w+10m)/N$. Work on the full lattice before restriction. For $G-I$ there are at most $(2m+1)^2$ product terms, each a weighted shift differing by at most $4\omega$. For $[Z,G]$ each also acquires a factor of modulus at most $4m$. For $Q'A_0-BQ'$ the Z terms combine into a commutator with factors at most $2m$, leaving a bounded contribution at most 7 per coefficient. Hence all three freezing errors are at most $f_0=10^5 m^3\omega$. The frozen bounds follow from Fourier orthogonality, with $[Z,G]$ costing twice the t derivative.

Sum squared window bounds over every translate. Each input occurs $L_w$ times. Each true output agrees with the localized output on at least $L_w-4m$ interiors because bandwidth is at most $2m$. Upper bound the square root of the ratio by $w=L_w/(L_w-4m)$. The resulting norm bounds for $G-I$, $[Z,G]$ and the excess of $\|Q'A_0-BQ'\|$ above T are

```math
g_0=(3e+f_0)w,\quad g_1=(24(e+30/J)+16/m+f_0)w,\quad g_2=(3+12/m+f_0)w-3.
```

Here $T<3$. As $g_0<1/2$, Q is unitary and $\|Q'\|\le2$. The inverse square root series at I has coefficients of modulus at most one. Thus $\|G^{-1/2}\|\le1+2g_0$. Telescoping commutators of powers and summing $\sum_{k\ge1} k2^{1-k}=4$ gives

```math
\|[G^{-1/2},A_0]\|\le4(g_1+6g_0),
```

using $\|P+iTH_A\|<3$. Expand $QA_0-BQ=(Q'A_0-BQ')G^{-1/2}+Q'[G^{-1/2},A_0]$. The total excess over T is at most

```math
u=6g_0+g_2(1+2g_0)+8(g_1+6g_0).
```

Finally $D^2/T^2\ge4a^2+T^{-2}>(1.0374128)^2(1+u/2)^2$ and $T>2$, proving the claimed strict ratio subject to the above estimates. The script bounds $\pi$ using $\pi/4=\arctan(1/2)+\arctan(1/3)$ and alternating remainders. It also rejects rounding the limiting expression to 1.037413. The dimension here is sufficient only. This example does not address the optimal constant.

Background credit for the finite-chain approach belongs to Monni's work on the two-line problem and the underlying variational comparison to Holden. No claim of priority is required for the test.
