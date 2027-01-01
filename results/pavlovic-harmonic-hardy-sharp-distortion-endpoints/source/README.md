# Sharp endpoint asymptotics of Pavlović's harmonic Hardy exponent

**Integrated original research candidate; independent proof and publication gate pending.**

For harmonic orientation-preserving \(K\)-quasiconformal homeomorphisms of the unit disk, \(K\) finite, let \(p_0(K)\) be the largest common Hardy exponent and \(k=(K-1)/(K+1)\). The combined theorem establishes
\[
p_0(K)=\tfrac12-\tfrac12 k^2+o(k^2) \quad(K\downarrow1),
\qquad
p_0(K)-\tfrac25=\Theta(1/\log K) \quad(K\to\infty).
\]
In particular, the exact limiting threshold at large distortion is \(2/5\). For all \(K>1\), \(1/(2K)<p_0(K)<1/2\), and \(1/p_0(K)\le5/2-1/[160(1+\log K)]\). The reciprocal threshold is achieved as a single map's logarithmic radial growth exponent and has an exact stationary-strip variational characterization. The large-distortion upper bound uses Zhong's recent arXiv:2612.42600v1 Theorem 1.1 and quantitative inequality (3) as cited and proved there; the lower construction does not use it.

The full intermediate-\(K\) function, largest-distortion logarithmic leading constant and exact endpoint Hardy membership of the extremizing maps remain open. No computation/GPU/LLM or measured performance claim. The proofs use mathematical stationary laws and scalar translation spectral analysis, not an actual random sampler or numerical transform.

Read in order:
1. [Near-conformal sharp expansion and stationary principle](near_conformal/README.md), literal immutable source manifest f6abd9503864c170b6a284edad2b1f7beabd9afc7486dbb8981912835c45f593.
2. [Large-distortion transition and global periodic construction](large_distortion/ADDENDUM.md), with [explicit rational parameter certification](large_distortion/PARAMETERS.md).
3. [Matching logarithmic approach rate](large_distortion/RATE.md), the final quantitative strengthening. The complete addenda are literal immutable source manifest 0f75988ed00a546603dd4f17a1cfce855f98deb8ad661e8a579b24a10c246b25; RATE.md supersedes the earlier addendum's explicit lack-of-rate qualifier.

Direct prior and scope comparisons are given in the individual source documents. In particular S. Das arXiv:2610.07770v1 Prop2.2 supplies the credited near-conformal sharp lower-growth example; the original matching upper is new. The large-K lower uses the new analytic transition and periodic construction, not Das's spiral. Zhong supplies the quantitative coefficient theorem used in the hyperbolic transport argument, not the large-K matching lower. Astala–Koskela provides the credited individual-map Hardy characterization.

The three deterministic exact scalar fixtures replay 159,823 + 145,697 + 28,082 = **333,602** controls. They check literal finite algebra/regime identities and are not substitutes for the continuous mathematics of the proofs. No external data or package dependencies beyond Python standard library. Run
    shasum -a 256 -c SHA256SUMS
    bash replay.sh
before independent gate. The nested manifests are included literally.
