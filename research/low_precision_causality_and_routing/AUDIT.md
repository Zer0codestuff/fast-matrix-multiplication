# Audit of the product count and stability results

20 December 2026. Archive revision `3dcccffc0a3abbf53c7683ce8f4feba76a846976`, including the preceding three commits `4086abd`, `e2b8bfd` and `2394526`. The [archive](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation) was read without changing its evidence. This review covers the eight new arguments, their immediate dependencies, selected prior certificates and the practical interpretation. It does not certify every search in the repository, the independent geometric rank claims about rectangular products, or priority.

**Verdict.** The matched upper bound is a serious candidate for a numerical analysis and algebraic complexity paper. I found no fatal step in the eight new arguments. The headline lower bound has a short independent proof. The main uncertainty concerns the asymptotic upper construction and priority. The result is partial in norm, arithmetic model and work exponent. It supplies no measured improvement on deployed hardware. The separate [rounding note](PREFIX.md) includes a reproducible 7 by 7 sign reversal and a conditional general lower bound on the number of susceptible output probes.

## Which statements survived scrutiny?

* [FRONTIER](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation/FRONTIER.md). For exact real bilinear circuits, $R$ counts independently perturbable products. The inputs have Frobenius norm at most one. $D$ is the worst spectral norm of the **absolute output derivative** at zero relative perturbation, at fixed dimension. Each scalar arithmetic operation can have its own relative perturbation. The model assumes exact inputs and ignores exponent range. Perturbing one product gives $D\ge a_r=\|U_r\|_F\|V_r\|_F\|W_r\|_{\rm op}$. Pair the exact decomposition with the trace tensor itself. Frobenius Cauchy-Schwarz gives
  $N^3=\sum_r\operatorname{tr}(U_rV_rW_r)\le\sum_r a_r\le RD$.
  Sharing linear maps does not break this argument.
* The matching exponent $D=N^{3-\tau+o(1)}$ for $N^{\tau+o(1)}$ work is the substantial part. The construction covers $\tau_0\le\tau\le3$, where $2.391117680724<\tau_0<2.391117680725$. A literal product limit $\lfloor N^\tau\rfloor$ is established for $\tau>\tau_0$. At the left endpoint the proof permits a subpower factor. Asymptotic exponent equality need not give $RD=N^3$ at finite size.
* At $N=2^L$ with $R\le7^L$, the general class gives $\delta=3-\log_2 7=0.19264507794239589\ldots$. The [rank-seven tree result](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation/SCHATTEN.md) has exponent 1 with a restriction at each node. The [hybrid result](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation/HYBRID.md) gives $0.678224648377\ldots$ with $7^L+\lfloor 7^L/L\rfloor$ products allowed. Both the class and the budget matter. The new exponent cannot be assigned to an ordinary Strassen implementation.
* [TRADEOFF](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation/TRADEOFF.md). For $0\le\delta\le0.26$ the unrestricted sharp formula covers $1/2\le s\le1$. The full three-regime formula on $0\le s\le3/2$ additionally bounds the product of the three spectral norms of each term by 1, or by a subpower factor. The unrestricted Frobenius case remains distinct.
* For actual bounded relative perturbations at the Strassen budget the joint estimate on $\mathcal E_\infty(u)/u$ is $C_\eta(N^{\delta+\eta}+uN^{3\delta/2+\eta})$, for sufficiently large size and sufficiently small $u$ depending on $\eta$. Therefore $0<u_N\le N^{-\delta/2}$ suffices. Here $\delta/2=0.09632253897119795\ldots$. The rounded cutoff $N^{-0.0963}$ is **larger**. Substituting it leaves an extra exponent $0.000022538971\ldots$ in the second term. A stronger result could enlarge the cutoff. Use the exact expression, or $N^{-0.097}$ as a conservative sufficient condition. Fixed BF16 or FP16 accuracy is a separate question.

## Critical proof checks

| Argument | Check and remaining scope |
| --- | --- |
| [Aggregation](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation/AGGREGATION.md) | The hash proof uses units $\pm1,\pm2$ modulo $6D+1$, even for composite moduli. Equal total degree forces cancellation for a non-edge. $E$ and $JE$ span the **same** complement of $\{\mathbf1,w\}$, so their two column sets are not jointly orthogonal. Orthogonality of different symbol spaces is sufficient. The normalization is $s/d^{n/3}$. Taking a partial trace gives $(D'/s)I_s$ and both Bernstein variance bounds equal $r'/m'\le1$. Check the limits at fixed stage count before increasing it. |
| [Uniform orientations](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation/UNIFORM.md) | The fourth-moment constant is $6/m$. Conditional contraction factors are at most $9\cdot6^3/10^4=0.1944$ and $6^4/10^4=0.1296$. The initial supremum is outside the expectation. Independent parent symmetrization precedes the use of nets adapted to the realized tree. Pair-square control closes at each finite depth by absorbing half its expectation. The slice-norm square sum permits the internal derivative estimate. This is the proof I would ask a specialist to reconstruct first. |
| [Rotations](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation/ROTATIONS.md) | Multiplicativity and independent sign tests give the two lower bounds. The weighted contraction factor $27\cdot6^3/10^4=0.5832$ stays below 1. The interpolation endpoints and the complementary singular-value splits give the required coverings. The infimum refers to block rotations of a fixed formula. |
| [Finite roundoff](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation/ROUNDING.md) | The positive series estimates bound all degrees by a fixed-block majorant. A strict work margin fixes the block before choosing $u$. Its Frobenius conclusion takes large size first and then $u\downarrow0$. The regularized mass is characterized without evaluating its minimum at every budget. The spectral claim has a different quantifier. |
| [Coding](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation/CODING.md) | The residual either has a 000 position or forces more than $6\rho\ell$ singleton positions. Six strings can accommodate at most $6\rho\ell$ required special letters. The distinct-task orthogonality argument needs only four strings. The ordinary-law frequency slack is positive but small. |
| [Dyadic construction](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation/DYADIC.md) | For $\tau=\log_2 7$ or rational $2.74\le\tau<3$, the finite enumeration and work slack support the eventual uniform result. The explicit $e=\delta+2/(3j)$ leaves a positive margin in both inequalities (4). At $N=8192$ the record limit in this particular rule is three bits, insufficient for an explicit formula, so the fallback is classical. |

For a scale check, the first allowed length in the specific $q=8$ aggregation is $n=7500$. This gives $\ell=2449$, $h=51$ and inner side $8^{2449}=2^{7347}$, a 2212-digit number. This describes one construction. It is not a necessary minimum for all possible algorithms, and the proof may need much larger lengths.

## Two corrections in the older certificate document

These issues concern [the earlier theorem file](../../fmm/.local/github-fmm/astra-research/branches/neon-stability-theorem/THEOREM.md), outside the four new commits. The new trace lower bound and matching construction are independent of these shortcuts.

### 1. The sufficient constant at line 72 misses short words

Theorem 1 assumes a bound for **every** positive length. Its $r$-letter sufficient criterion only reduces long words to length $r-1$. At $r\ge3$ the displayed prefactor can miss shorter lengths.

Use one state, grouping depth one, classical $2\times2$ multiplication, unit weights and exact diagonal Grams. For every output digit both transfer matrices are $[2]$. Choose $r=3$ and $\Lambda=4$. The proposed test passes since $8\le16$. Its constant is $C=4/16=1/4$. At length one it predicts $2\le1$. For all-ones inputs choose positive relative errors at every multiplication and output addition. The actual error is $2((1+u)^2-1)$ while the displayed consequence would give only $(1+u)^2-1$.

This issue persists for the smallest admissible peeling ratio. Use two alternating states and classical multiplication with diagonal majorizers equal to six times the true diagonal in the first state and equal to it in the second. Every transfer matrix is $M=((0,12),(2,0))$. At lengths 1, 2 and 3 the vectors $\mathbf1^TM^j$ are $(2,12),(24,24),(48,288)$. The least ratio is 12. The proposed constant $2/3$ gives 8 at length one, where 14 is required.

A sufficient replacement for either side is

$$
C_X=\max_{1\le j<r}\ \max_{|w|=j}\Lambda_X^{-j}\mathbf1^T M_X(w)\mathbf1.
$$

This covers the base lengths. Successive left peels against a nonnegative remaining suffix cover all longer ones.

I reconstructed the [248-term transfer certificate](../../fmm/.local/github-fmm/astra-research/branches/neon-stability-theorem/certs/neon248_49state_peel3.json.gz) from the scheme and transition data. All 486 blocks were distinct, covered and had positive weights of the required lengths. Translation symmetry permits fixing the last digit to zero when checking the three-letter inequalities. Using exact rational comparisons gives the following normalized totals, rounded here for display.

| Side | Length one | Length two | Original constant $49$ times length two |
| --- | ---: | ---: | ---: |
| U | 48.280787 | 47.846535 | 2344.480194 |
| V | 48.280300 | 47.845781 | 2344.443269 |

Both short lengths are covered in this actual instance and $\sqrt{\Lambda_U\Lambda_V}<998.356748$ survives. The [six-level result](../../fmm/.local/github-fmm/astra-research/branches/neon-continuation/README.md) uses two-letter peeling, which has no missing positive length.

### 2. State the weighting condition for exact sign cancellation

The uniform sign average at line 148 is valid. An actual weighted block with a common child Gram $H$ has off-diagonal entry $H_{pq}\sum_r\alpha_r S_{r,p}S_{r,q}$. Exact cancellation needs that weighted sum to vanish for each relevant pair. Arbitrary path weights in Theorem 1 need not provide even a common child Gram.

For a concrete check split each Strassen term into 16 equal copies, each carrying weight $1/16$ in the formula. Assign the 16 pairs of two-entry diagonal sign vectors once each to those copies. Use the same split kernel at the children, all merging at the boundary, and fix outer and inner output $(1,1)$. For outer left coordinate $(1,1)$ only original terms 1 and 5 contribute. The unit-weight child Gram has off-diagonal entry 1 between $(1,1)$ and $(2,2)$. Give the all-positive sign copy analysis weight 2 at each of those two branches, all others weight 1. The unweighted sign sum vanishes. The weighted residual is $2/16=1/8$. Thus the text should distinguish averaging from a deterministic cancellation guarantee. Direct Gram checks for specific certificates do not require that guarantee.

## A stricter transfer check using the same evidence

I reconstructed the nonnegative transfer matrices from the fixed archive and extended the suffix inequalities. The [additional integer verifier](check_transfers.py) checks the original three-letter rate and short lengths for the 248-term case. It then verifies these improved upper bounds for the same stored diagonal majorizers. The original Gram checks remain prerequisites.

| Controller | Previous reported upper bound | New certified $B\le$ | Longest word needed |
| --- | ---: | ---: | ---: |
| Six-level Strassen | 6.444402 | 6.444400609 | 4 |
| Winograd, three-level groups | 12.940834 | 12.93373 | 5 |
| Laderman, two-level groups | 23.815503 | 23.752 | 6 |
| 248 terms, 49 states | 998.356748 | 991.75 | 10 |

Each base belongs to a different fixed controller and grouping. Across a row, the numbers bound the leading transfer factor in a max-entry error estimate. The improvement changes the estimate alone. It does not change arithmetic, prove the exact joint spectral radius or measure rounding on hardware. In particular, the two-letter bounds for Winograd and Laderman should be described as certified upper bounds.

**Proof of the check.** For a transfer side start each leading letter $a$ with the row $v=\Lambda\mathbf1^T-\mathbf1^T M(a)$. Multiply on the right by every possible next nonnegative matrix. Discard a row as soon as every coordinate is nonnegative, since no continuation can make it negative. If all rows have disappeared by word length $r$, the peeling inequality holds for every length-$r$ word. For $n$ states let $c$ be the largest column sum of any transfer matrix. A convenient uniform constant for all shorter lengths including zero is $C=n\max(1,c/\Lambda)^{r-1}$. In particular the step missing in the older criterion is covered.

The base is $B=(\Lambda_U\Lambda_V)^{1/(2k)}$ at grouping depth $k$. For the six-level case the rates are 71632.27204 and 71627.80342. The other three use $\Lambda_U=\Lambda_V=B^k$ at the target value in the table. All comparisons use rationals or signed integers. For 49 states all first letters are conjugate by simultaneous translations, so the first can be fixed to zero. The fast test takes conservative floors after multiplication by a nonnegative matrix and bounds every intermediate partial dot product within signed 64-bit range. An independent sparse replay with unscaled arbitrary-precision integers gave the same surviving branch counts at each depth.

~~~text
U    1  49  865  1765  3801  10022  5806  713  1  0
V    1  49  861  1726  3612   8452  3537  155  0
~~~

Run `python3 -B check_transfers.py` from this review directory with NumPy after the archive checks below. The checker reads the original compressed certificates and verifies their digests.

I also compared the displayed strict decimal base bounds with exact powers of the stored rationals. The checked endpoints hold. In the older theorem file two logarithms need editorial correction. The Laderman two-letter value has base-three log $2.8857648685\ldots$ (line 198). The stationary 48-term value has base-four log $3.3954465413\ldots$ (line 204). The respective nearest four-decimal values are 2.8858 and 3.3954.

## What was run

Checksums in the main, adversarial and older certificate manifests matched. The following commands summarize the checked paths. Use Python 3.13 with NumPy 2.5.5, SciPy 1.18.1, SymPy 1.14.0 and assertions enabled. The installed SymPy package was made available from a second local environment for the 3.13 run. The nine main programs also passed under Python 3.12.

~~~sh
cd fmm/.local/github-fmm/astra-research/branches/neon-continuation
shasum -a 256 -c SHA256SUMS
shasum -a 256 -c ADVERSARIAL.sha256
for f in frontier coding dyadic signing schatten hybrid adversarial period6
do
  python3 -B "$f.py" || exit 1
done
python3 -B deterministic.py --depth 3 --replay
cd ../neon-stability-theorem
shasum -a 256 -c SHA256SUMS
python3 -B verify_all.py
~~~

The small promotion checks 512 mixed triples and 4096 coefficients of a $4\times4$ product. The coding replay checks 262144 Walsh pairings and a two-task instance. The deterministic replay covers 343 products and 1674 additions. The period-six checker covers 256 blocks and 512 Gram inequalities. The 64 by 64 exact recursive replay at both starts used 117649 products and 681318 additions. These finite checks cannot prove the infinite size arguments, the probability estimates, or novelty.

## Literature and a precise next theorem

[Demmel et al.](https://arxiv.org/abs/math/0603207) connect polynomial stability to the arithmetic exponent. [Dai and Lim](https://arxiv.org/abs/2207.08769) study bilinear growth and tensor nuclear norms. [Solomonik and Bläser](https://arxiv.org/pdf/2610.26563#page=20) analyze contraction aggregation and accuracy using norms of full maps. [Liu](https://arxiv.org/abs/2612.21447) studies precision for fixed-size programs with exact affine maps. I did not identify the same matched exponent including perturbed internal arithmetic in these sources. This comparison is insufficient for a priority claim.

The arithmetic benchmark $2.3713$ is obsolete. [Amanov, van den Berg and Zuiddam](https://arxiv.org/abs/2610.30054) give $\omega\le9/4$ over every field. [Pass](https://arxiv.org/abs/2610.28627) gives a constructive approach. The [local Taylor-grid argument](../../fmm/astra-research/branches/astra-D/FMM-C10-independent-audit.md) already discusses this arithmetic target. The following reduction is conditional on the block-rotation theorem above. It suggests exactly what to check on a proposed construction.

**Target.** To reach work $N^{9/4+o(1)}$ and first-order spectral coefficient $D=N^{3/4+o(1)}$, it is necessary and sufficient to find exact real square formulas on an unbounded sequence of sides $b$ with

$$
R\le b^{9/4+o(1)},\qquad
S=\sum_i\|U_i\|_F\|V_i\|_F\|W_i\|_{\rm op}\le b^{3+o(1)}.
$$

Necessity follows from $b^3\le S\le RD$. For sufficiency, put $K=\lceil b^{9/4}\rceil$. Split each nonzero term into $\lceil K a_i/S\rceil$ equal copies by scaling one leg inversely. There are at most $R+K$ terms and the largest $a_i$ is at most $S/K$. The sum $\Gamma$ of the products of three Frobenius norms is unchanged and satisfies $\Gamma\le\sqrt b S$. The two invariants of the local rotation theorem are therefore at most $b^{3/4+o(1)}$ and $b^{1/2+o(1)}$. Apply that theorem at each fixed base with a shrinking exponent tolerance, pad and diagonalize as in FRONTIER. This yields the stated work and derivative exponents. The missing step is the mass bound for actual near-$9/4$ formulas. The reduction alone gives neither that bound nor a strict endpoint product cap.

## A practical target and a stopping rule

I would pursue exact full-range symmetric INT8 inference for large token batches. Freeze a row-local reference including quantization groups, rounding, integer accumulation, scales and FP32 rescaling order. Require bit equality to that INT8 operator and invariance to other requests. Measure accuracy against the original model separately.

[Xie et al., Section 5](https://arxiv.org/pdf/2609.39816#page=9) already give a mathematical correction for codes up to 127. Their timed deployment uses a different, more restricted path. Their [H100 comparison](https://arxiv.org/pdf/2609.39816#page=29) reports 0.925 and 1.32 times the corresponding classical INT8 times on H20 and H100 for their earlier one-level implementations, across 13 projection shapes with 8192 rows. These ratios are medians, include quantization and use the authors' matched baselines. They are separate from optimized H20 throughput figures. No local NVIDIA measurements were made.

* First measure half-size efficiency on the intended GPU. If eight half-size calls cost $q$ times one full-size call, seven independent calls of equal cost leave $1-7q/8$ of baseline time for everything else. In a separate 70B shape test the authors measured $q=1.13$ with cuBLASLt on H100. This would leave about 1.125 percent in that simple schedule. Fusion or a changed execution schedule must earn its benefit under a complete comparison.
* Keep the full symmetric range from $-127$ through $127$. With integer linear pre-sums and no corrections, fitting every signed input into INT8 entails coefficient 1-norm at most one, by choosing aligned input signs. This prevents mixing. Test exact, fused handling of individual overflows. Long rows with a single overflow should not require an entire dense correction.
* A small synthetic screen checked a tempting shortcut. Generate 32768 independent rows of 128 standard normals with NumPy `default_rng(20261220)`, scale each row's absolute maximum to 127 and round to nearest. Add the first 64 codes to the final 64, elementwise. An integer offset can fit an entire row into signed INT8 exactly if its range is at most 255. Only 15.60 percent of rows passed, and none of the 512 consecutive groups of 64 rows passed as a whole. This small screen only describes this synthetic distribution. Production activations require a separate measurement.
* Compare a fused candidate with the fastest matched classical implementation, including cuBLASLt where applicable. Charge for all quantization, packing, transfers, correction, rescaling, fallback and additional memory. Test long prefill first, distinguish it from single-token decode, then test end-to-end first-token latency and energy per input token on two models and two GPU generations. Use randomized paired runs and confidence intervals. My proposed success bar is at least 10 percent lower end-to-end energy per input token during prefill, no worse p95 first-token latency, and zero output-bit differences. This is an experimental goal.
