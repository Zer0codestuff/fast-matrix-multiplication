# Exact signed-integer GEMM with three half-precision products

We use a redundant two-digit integer representation to compute signed integer matrix products using three half-input, float32-accumulator GEMMs and exact int64 reconstruction. On an Apple M4 Mac, the implementation took **22–23% less wall time** than the fastest matching exact comparator in two preregistered workloads across both seeds. It also improved a full signed-int16 workload by **21–22%**. The result is about exact bounded integer multiplication and this device, not conventional floating-point GEMM, new ordinary matrix multiplication exponents, LLM performance, energy or CUDA.

## Code and exactness

For a port cap T≥1, encode any |x|≤T(T+2) by decomposing |x|=(T+1)q+r. Put d0=sgn(x)(r−q), d1=sgn(x)q and d2=sgn(x)r. All three ports lie in [−T,T] and d2=d0+d1. With R=T+2 we have x=d0+R d1. Apply the same code to both factors and use the classical Karatsuba identity

    P0=A0 B0;  P1=A1 B1;  P2=A2 B2
    AB=P0+R(P2−P0−P1)+R²P1.

The decoder reconstructs int64, not an approximate floating output. If T fits the half input's exact integer range and K T²≤2^24, each plane is exact in an IEEE direct dot-product implementation with ordinary Float32 addition or FMA: every product and partial sum is an in-range exactly representable integer independent of the order. The bound is conditional on the hardware accumulator following that model, not an extrapolation from tests to every accelerator. We separately checked all outputs on the tested device. T=181 supports the **entire signed-int16 range at inner length K≤512**. Endpoints also have to fit int64, which they do for these workloads.

## Sharp centered-affine port window
Scope: each input word x is mapped to up to three arbitrary integer functions f_l(x) in [-T,T], all sending zero to zero; y has its own g_l. The only cross-input operations are corresponding GEMM planes, followed by fixed affine scalar recombination. We may restrict ordinary MM to one matching raw pair (others zero). The affine constant then disappears and the problem is xy=sum_l c_l f_l(x)g_l(y) for every signed x,y in [-H,H]. This lower concerns per-word codecs with fixed recombination; it is not an impossibility for nonlinear residue reconstruction, uncanceled bias words, arithmetic on multiple chunks, or unrestricted matrix rank.

Let U and V be the spans of the corresponding code vectors. Any one-dimensional code on either side would need a single integer bounded coordinate injective on >2T+1 inputs, since evaluation at the opposite word 1 recovers x or y. For H>T both dimensions are at least two. The diagonal pairing of nonzero c_l has restricted rank one, with left and right functionals F,G satisfying F(f(x))=x and G(g(y))=y. Its rank is at least dim U+dim V−r (r is the number of nonzero decoder weights), by nondegeneracy in the full r-space. Thus r=2 is impossible and for r=3 both U,V are planes.

A zero coordinate in the primitive integer normal of U would put a coordinate unit e_j in U. Then c_j g_j(y)=F(e_j)y. Bounded integer cardinality forces F(e_j)=0 and g_j≡0. Thus V is the opposite coordinate plane. Its two unit axes in turn force the corresponding F pairing to vanish or one bounded f_l to be injective. Both contradict nonzero pairing. So all three entries of each normal are nonzero. If some entry of a plane's primitive normal has absolute value d≥2, projection away from that entry is injective and its integer pairs obey a primitive congruence a x+b y≡0 mod d. Put g=gcd(a,d). Since gcd(a,b,d)=1, restrict y to one residue mod g, then x to one mod d/g. There are at most ceil((2T+1)/g)·ceil((2T+1)/(d/g))≤(2T+1)(T+1) such points in the box. This is fewer than 2T(T+2)+1. Therefore no larger code range arises from such a plane.

The remaining normalized plane is the hexagon H_T={(x,y): |x|,|y|,|x+y|≤T}, using independent sign changes. The recovery functional F on its two lattice coordinates is rational: two independent lattice codevectors map to integers. If its denominator d>1 in primitive common-denominator form, integrality puts the chosen codevectors back in a primitive congruence, with the same small cardinality limit. It remains to show that **every integer linear projection of the centered hexagon** has contiguous symmetric radius ≤T(T+2).

Use the three interchangeable coordinates x,y,−x−y. Subtract the same number from the three coefficients, permute, and if needed negate; write the functional as a x+b y with 0≤a≤b/2. If the range contains 1 then gcd(a,b)=1; the a=0 case is immediate. Its projection modulo b comes only from the 2T+1 possible x labels. A contiguous interval of radius>T therefore forces b≤2T+1: it contains min(b,2H+1) distinct residue classes. For b≤T+2 the maximum value of the functional is bT≤T(T+2). Assume b≥T+3 and let d=b−a.

* If d≤T, the residue with x=−d has two and only two allowed row representatives, x=−d and x=a. The upper endpoint in this residue is bT−a d in both rows, by |x+y|≤T. Its next value (plus b) is missing, so H≤bT−a d+b−1. For a,d≤T this expression increases in each coordinate and is at most T²+2T−1.
* If d≥T+1, take the unique row x=b−T−1>0 for its residue; shifting by ±b leaves the box. The maximum in this row is bT−d(b−T−1). The next congruent value is missing. In the bound bT−d(b−T−1)+b−1 the coefficient of a with d held fixed is T−d+1≤0. Maximize at a=1, obtaining (2d+1)T−d²+d≤T²+2T for d≥T+1.

The codec attains equality. Thus T(T+2) is optimal even among arbitrary centered integer encoders and fixed affine reconstruction in this three-plane architecture, not merely among usual choices of radix. By taking one inner basis entry, the lower also applies to fixed same-shape GEMM plane plans on every rectangular shape. No claim is made for different port caps on different planes.


## Native Apple M4 measurements

macOS 27.0, Apple M4 (10-core Metal GPU), native MPSMatrixMultiply Float16→Float32; the conversion kernels and final int64 reconstruction use Metal. Timing is median **cold-code elapsed time**, including both GPU input encoders, complete GEMMs, final reconstruction and synchronization. All methods use preallocated GPU-shared buffers. The exact four-plane comparator stores no unused sum plane and computes the two distinct cross products. Prepared Accelerate DGEMM and three SGEMMs were also tested, with their preparation excluded to favor those CPU comparators; both were slower than GPU4 on these rows. Clock values and gains refer to the hardware here, not to an arbitrary algorithm or any LLM.

| (M,K,N), input range | GPU3 / GPU4 (ms), seed 231226 | GPU3 / GPU4 (ms), seed 528031 |
| --- | ---: | ---: |
| 2048 × 2048 × 2048, ±8280 | 16.226 / 20.977 | 16.051 / 20.695 |
| 3072 × 2048 × 3072, ±8280 | 34.489 / 44.897 | 34.340 / 44.820 |
| 4096 × 512 × 4096, full int16 | 18.181 / 23.325 | 18.612 / 23.678 |

The complete corrected and full-int16 panels ran 588 timed calls and compared 3,170,893,824 output entries against an independent integer-certified binary64 reference, with zero mismatches; the reference was also checked at separate exact scalar integer positions per shape. Not all tested shapes cleared the 20% locked threshold. An independent Mac rerun at 2048³, seed 781619 and five repeats, measured 15.681 / 20.292 ms for the same cold comparison (22.72% lower); all 30 timed calls matched, 125,829,120 output entries. The reference checks were outside timing for everyone.

Build and run on Apple Metal (the second argument is the seed; the first is repetitions):

    xcrun clang++ -O3 -std=c++20 -ffp-contract=off -fobjc-arc bench.mm \
      -framework Foundation -framework Metal -framework MetalPerformanceShaders \
      -framework Accelerate -o bench
    ./bench 7 231226
    ./bench 7 528031
    ./bench 7 231226 -2
    ./bench 7 528031 -2
    ./bench 5 781619 1

The two -2 runs exercise the full signed-int16 panel; final argument 1 selects 2048³. Benchmarks output per-run CSV and validate every result. Timing is not expected to be byte-identical across runs. `python3 -B verify.py` checks the arithmetic fixtures and the arithmetic of the pinned median summary; it does not simulate or replace Metal measurements.

Karatsuba's identity is classical. Relevant primary comparisons are [Ozaki-II](https://arxiv.org/abs/2504.08009), [integer-based Ozaki analysis](https://arxiv.org/abs/2506.11277), [EmuGEMM](https://arxiv.org/abs/2606.25453), [2M Gaussian-integer GEMM](https://arxiv.org/abs/2609.05419), and [SubCuber PLDI 2026](https://pldi26.sigplan.org/details/pldi-2026-papers/24/Compiling-Strassen-like-Matrix-Multiplication-Algorithms-to-Fast-CUDA-Kernels). They establish precision emulation, fusion and related arithmetic precedents, not a basis for cross-device speed comparisons. The new claims here are the interval optimum in the centered three-plane affine-decoder model and the matched measured Apple M4 result. No claim about nonlinear CRT or every exact GPU kernel.

Two close precedents deserve explicit credit. [Pogue–Nicolici, Karatsuba Matrix Multiplication and its Efficient Custom Hardware Implementations](https://arxiv.org/abs/2501.08889) studies Karatsuba matrix multiplication and custom acceleration. [GPUFiniteFieldMatrices.jl, Karatsuba arrays](https://github.com/p-adic-cohomology/GPUFiniteFieldMatrices.jl#karatsuba-arrays) already implements three-product Karatsuba on Metal for a different exact modular task using canonical nonnegative components, Float32 storage and accumulation stripes. Thus neither applying Karatsuba to matrix products nor using three products on Metal is new. The claim here is the sharp centered signed half-port interval and the matched measured exact signed-int64 workloads above; the modular package is not an interchangeable same-format timing baseline.
