# Can rounding a fast product change an earlier output row?

Research note, 20 December 2026. This is a separate audit calculation. The observation about dependencies between rows has a direct precedent in [Xie et al., Sections 3 and 4 and Appendix A](https://arxiv.org/pdf/2609.39816#page=7). Their Theorem 1 imposes a restriction on the support of each individual product. The proposition below allows mixing and cancellation. It imposes a particular rounding rule and tests the resulting outputs. I make no priority claim for the argument.

## A two-entry witness for the archived 7 by 7 formula

Use one-based indices, matrix units $E_{ij}$ and the [248-term formula](../../fmm/.local/github-fmm/astra-research/branches/neon-square-hunt/7x7x7_m248_ZT.fmm). Round each input linear form once to the indicated low precision, then multiply and decode in FP32. Inputs are already exactly representable. Take

$$
A_0=tE_{45},\qquad A_1=tE_{45}+E_{66},\qquad B=E_{55}.
$$

In exact arithmetic **both entire products are identical**, since $E_{66}E_{55}=0$. Both equal $tE_{45}$. The one-level computation gives

| Pre-sum format | $t$ | Computed entry $(4,5)$ for $A_0$ | Same entry for $A_1$ |
| --- | ---: | ---: | ---: |
| BF16 | $2^{-10}$ | $+2^{-10}$ | $-2^{-10}$ |
| FP16 | $2^{-13}$ | $+2^{-13}$ | $-2^{-13}$ |

In the file's order, counting the first product as 1, terms **124 and 130** each use $1+t$ on the left with net right and output coefficient $+1$ for this entry. Rounding them to 1 removes $2t$. All other terms affecting this output retain their exact small contribution. Every subsequent sum in this direct evaluation fits FP32 exactly. All partial sums are multiples of $t$ with magnitude at most $248(1+t)$, so even in the FP16 case the scaled magnitude stays below $2^{24}$. The effect survives reordering these output additions. Halving both choices of $A$ puts both inputs in the Frobenius unit ball and halves both outputs, preserving the reversal without subnormal inputs.

This example targets a potential low-precision evaluation of an earlier finite scheme. It is consistent with the newer worst-case absolute norm bounds. The measured effect is a change in a specific output when a later row changes. It is neither evidence of a fault in an installed model nor a frequency estimate for a workload.

### Reproduce

Run the [witness generator](prefix_witness.py) in this directory with assertions enabled and NumPy installed. The optional second command evaluates the original ordering in PyTorch on CPU as well.

~~~sh
python3 -B prefix_witness.py
python3 -B prefix_witness.py --torch
~~~

The script checks the scheme digest, ternary coefficients and all $7^6=117649$ scalar coefficient identities for each role choice. It reads a trace-order decoder $W_{ji}$ for output $(i,j)$. The direct floating-point calculation uses CPU casts to BF16 or FP16, FP32 products and FP32 additions. The integer calculation instead determines which linear forms lose their small term. Both give the same counts for the original order.

Take $A=tE_{i\ell}+E_{hf}$ with $h>i$, $B=E_{bc}$ and read output $(i,j)$. The comparison is to the corresponding output with $E_{hf}$ removed, which is exact on this probe. Vary all indices. There are $\binom{7}{2}7^5=352947$ scalar probes per format. With the original labeling, 8844 outputs differ and 13 strictly reverse sign. There are 231 distinct triples $(i,\ell,j)$ affected by at least one choice of $(h,f,b,c)$. A strict reversal requires opposite nonzero signs.

I also evaluated the six trace roles (three cyclic shifts, with or without swapping the first two factors and transposing all three) and every one of the $7!$ row orders. For the 30240 choices, the integer counts range from 7912 to 18182 differences and from 11 to 25 strict reversals. These are counts of choices, which need not all be inequivalent. They do not cover general changes of basis or modified arithmetic. The integer reduction works because when $U_{r,hf}\ne0$ the small summand vanishes under rounding, regardless of its sign. For fixed $i,h,f$, the response removed, divided by $t$, has entries

$$
L_{(\ell,j),(b,c)}
 =\sum_{r:U_{r,hf}\ne0} U_{r,i\ell} W_{r,ji} V_{r,bc}.
$$

The exact response on the small probe divided by $t$ is the identity. Thus the number of differences is the support size of $L$, and a strict reversal occurs at each diagonal entry $L_{aa}>1$. Accumulating each ordered row pair once suffices to evaluate every order.

## A general obstruction under one rounding of each linear form

**Proposition.** Let an exact ternary formula for real $m\times k$ by $k\times n$ multiplication have $R$ terms. Its input and decoding coefficients belong to $\{0,1,-1\}$. Each left input form has support size at most $2^p$. Evaluate the input forms exactly and round each once to binary precision $p$ (including the leading bit), to nearest. Use exact products and decoding, or a wider arithmetic that is exact on these probes. Assume the exponent range includes $t=2^{-p-2}$ and the integers of magnitude up to $2^p$, without overflow or underflow.

For at least $mkn-R$ distinct triples $(i,\ell,j)$, one can take a matrix unit $B$, set the first $i$ rows of $A$ to those of $tE_{i\ell}$, and change only **later** rows from zero to entries in $\{0,\pm1\}$ so that the computed output $(i,j)$ changes by at least $t$ in magnitude. Different triples can use different probes. In particular, output prefix invariance for all inputs in this model forces $R\ge mkn$.

**Argument.** Fix $i$ and use a later-row array $Z$ with independent entries equal to 0 with probability $1-x$ and to each of $+1,-1$ with probability $x/2$. Entries up to row $i$ are zero. Test $A=Z+tE_{i\ell}$ and $B=E_{bc}$. Write $s_r$ for the number of nonzero left coefficients of term $r$ in later rows and $q_r=\langle U_r,Z\rangle$. Each $q_r$ is an exactly representable integer. At a nonzero such integer the distance to the closest distinct representable neighbor is at least $2^{-p}$. Consequently

$$
\operatorname{RN}_p(q_r+t U_{r,i\ell})
  =q_r+t U_{r,i\ell}\mathbf{1}_{q_r=0}.
$$

Every right form on $B$ has value $0,\pm1$. The $q_r$ contributions cancel in row $i$ by exactness on $Z,B$. In particular the computed response divided by $t$ is an integer. The probability of $q_r=0$ depends only on $s_r$ and equals

$$
f_s(x)=[z^0]\left(1-x+\tfrac{x}{2}(z+z^{-1})\right)^s.
$$

Here $[z^0]$ means the constant Laurent coefficient. The coefficient of $x^s$ is $(-1)^s2^{-s}\binom{2s}{s}$, from $(z-1)^{2s}/(2^s z^s)$. Thus $f_0=1$ and the polynomials of distinct degrees $s$ are linearly independent.

For fixed $(i,\ell,j)$ consider the whole row of responses indexed by $(b,c)$. Its expectation divided by $t$ is

$$
\sum_s f_s(x) \sum_{r:s_r=s} U_{r,i\ell} W_{r,ji}\,\operatorname{vec}(V_r)^T .
$$

If the triple is unaffected by every later-row probe for every $B=E_{bc}$, this equals the coordinate vector $e_{(\ell,j)}^T$ for every $x$. Independence of the polynomials implies that the $s=0$ group alone equals this coordinate vector. Only terms whose **last nonzero left row is $i$** contribute to that group, since $U_{r,i\ell}$ must be nonzero. The coordinate vectors for distinct $(\ell,j)$ are linearly independent. Hence at most as many triples can be unaffected at row $i$ as there are terms ending there. These term sets are disjoint across $i$. At most $R$ triples are unaffected. Every nonzero difference has magnitude at least $t$ because the scaled responses are integers. This proves the proposition.

For the archived formula the general bound is $343-248=95$ triples. Its largest left support is 37, and at most 45 terms contribute to one output. With FP16 pre-sums the absolute scaled contribution bound for all the proposition's probes is $45(37\cdot8192+1)<2^{24}$, so FP32 is exact in this direct realization. BF16 satisfies a smaller bound. The 231 triples above are witnessed even on the more restrictive single-later-entry probes.

The proof does not cover adaptive scaling, integer compensation, arbitrary coefficients, a general network of rounded additions, or nonlinear decoders. It warrants independent review. It does not impose a lower bound on algorithms using exact integer intermediates followed by a fixed, row-local rescaling.

## Small sanity check

For ordinary Strassen set $A=\operatorname{diag}(a,d)$ and $B=I/2$. Then $\widehat C_{11}=\operatorname{RN}_p(a+d)-d-a/2$. Taking $a=t$ and switching $d$ from 0 to $1/2$ reverses the output from $t/2$ to $-t/2$. I also checked a corresponding input pair separately for each of the 128 signed permutation and transpose codes of the local Strassen implementation in both formats. If the central trace term has legs $U,V,W$, then $UV=W^T$. Take $A=\operatorname{diag}(t,d)U$ and $B=V/2$. Only the central left form loses $t$, which reverses the nonzero entry of the first row. The witness may depend on the code.
