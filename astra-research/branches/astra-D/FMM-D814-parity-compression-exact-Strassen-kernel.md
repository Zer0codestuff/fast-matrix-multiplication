# D814 — Exact symmetry reduction of the Strassen absolute-kernel injective norm

For the unscaled classical Strassen absolute coefficient tensor K in the F303 error model, the **exact** trilinear Euclidean injective norm is
\[
 \nu(K) = \frac{7+6r+3r^2}{\sqrt2(1+r^2)^{3/2}},
 \qquad r>0,\quad r^3+4r^2+5r-2=0.
\]
It lies strictly between 5.63716585 and 5.63716587. This is the exact coefficient-kernel bound for Frobenius inputs and Frobenius output, not the exact worst actual rounding error. It improves the single-level tail 6.200 from the flattening bound, independently of macro optimization. For the F303 two-level macro, the full injective norm on 16×16×16 equals **exactly** the injective norm on an explicit 8×8×8 block. This lets any later certificate use an input-pair Gram of size 64 rather than 256 without relaxing the injective problem. The macro's reduced exact numerical value is not certified in this note.

## General even-parity compression

Write \(\nu(T)=\sup_{\|x\|_2=\|y\|_2=\|z\|_2=1} |T(x,y,z)|\). Suppose a real tensor T is invariant under the simultaneous action of an orthogonal involution in each of its three modes. Decompose each mode into plus and minus eigenvectors. All odd-total-minus blocks vanish, so the four surviving blocks are +++, +−−, −+−, −−+. Let M and a,b,c be their respective injective norms. If a,b,c≤M/2 then **ν(T)=M**. Indeed split each unit vector according to parity and let X,Y,Z be the nonnegative ratios of its minus/plus norm, interpreting zero plus norms by continuity. The triangle inequality and multilinearity bound T by M times
\[
 \frac{1+(XY+XZ+YZ)/2}{\sqrt{(1+X^2)(1+Y^2)(1+Z^2)}}\le1.
\]
Squaring proves the last inequality: XY+XZ+YZ≤X²+Y²+Z², and ((XY+XZ+YZ)/2)²≤(3/4)(X²Y²+X²Z²+Y²Z²). The reverse bound restricts to the three plus spaces. In general block norm compression is established methodology (e.g. [On norm compression inequalities for partitioned block tensors](https://link.springer.com/article/10.1007/s10092-020-0356-x)); this gives an explicit sufficient condition for **exact** compression with this symmetry, and the certified Strassen instances.

## The two exact symmetry verifications

For 2×2, the simultaneous physical index flip 0↔1 in all three axes permutes the four coordinate labels by i↦i xor 3 in each of the three tensor modes. For the F303 two-level macro with children (0,3,2,3,2,1,1), bitwise xor 1 of all three physical 4-valued axes permutes each 16-coordinate mode by i↦i xor 5. Exact entries of each kernel satisfy the respective invariance; the checker also replays the underlying tape's 64 and 4096 Brent coefficients.

Use integer rows e_i±e_(i xor mask) for i below its partner. Contraction of these rows gives integral Walsh blocks that must each be divided by 2√2 (each axis separately by √2). Three odd-block bounds follow from a suitable flattening of each and exact rational LDL: all are below 12/5 for the seed, below 10 for the macro. For the +++ seed block, its (0,0,0) entry alone gives a squared lower bound 49/2 > (24/5)². For the macro a rational-direction witness gives squared lower bound 4644013609/8807184 > 22², so both meet the half-norm condition. The macro's certificate records the entire integer 8×8×8 reduced block.

The seed's reduced integer tensor is fully symmetric, with entries 14,4,2,0 by number of occurrences of its second coordinate. By [Banach's symmetric tensor norm theorem, in Friedland–Lim §5](https://arxiv.org/abs/1410.6072), it suffices to take the same vector in all modes; nonnegative coefficients permit a nonnegative vector. Its resulting degree-three objective is (14x³+12x²y+6xy²)/(2√2). Divide by x³ and enforce unit length to obtain the displayed ratio. The derivative sign is minus the sign of 3 times (r³+4r²+5r−2), which has a single positive root and brackets the unique interior maximizer. The endpoints have smaller values; rational root bracketing certifies the numerical enclosure.

Replay: verify_D814_parity_injective_absolute_kernel.py; certificate verify-D814-parity-injective-absolute-kernel.json. The application is specific to the classical seed and the named exact macro. It does not claim that norm-optimal recursion, or a particular floating-point hardware kernel, must exhibit the same symmetry.
