# A continuum of mask densities with strict work and a sharp restricted separation

This is a distinct corollary of the connected periodic-cover
theorem (RR-SUNIT-INTERCEPT-PERIODIC-RANDOM-COVER-SHARP-SEPARATION.md).
For every sufficiently large integer scale s with s≤m, construct
a connected bipartite output mask on N=2^(m+s) vertices per side,
having E=2^(2m+s) edges. All associative unital rings admit exact
ordered circuits at w≤2^(2·10^-9 s) with
```
           O(E) total scalar arithmetic,
           E + O(E 2^(-10^-9 s)) paired data products.
```
Constants are uniform even when m/s tends to infinity. In the
coordinate-preserving physical dense-call comparator the
separately charged rank is Ω(E max{1,w s/m}); when s/m is a
fixed positive constant it is Θ(Ew), matching the naive calls.
No assertion of dense square speedup, arbitrary prescribed-mask
coverage, or intrinsic rank lower. Some projected masks here have
4-cycles, so the comparator proof is not based on being C4-free.

Thus for any fixed σ in [3/2,2), choose
s=floor((2−σ)m/(σ−1)), yielding E=Θ(N^σ), polynomial width,
and the sharp restricted separation in a single connected
family. For a nearly dense example s=ceil((log_2 m)^2), density
E/N²=2^(-s), the width can be superpolylogarithmic in N while
the compiler gap Ω(w s/m) still tends to infinity. The thick
label regime cannot be replaced by an arbitrary-assignment
mask on these dimensions.

## 1. Shrink only the intercept repetition, not the random quotient

Set F=3·10^7 and choose a refined S-unit genus
s/F≤g≤2.1 s/F. Construct A,X,C exactly as in the main binary
two-projection S-unit proof, using the degree-m place. Their
dimensions, in particular q≤2371g, are small enough for its
injective evaluation since s≤m. Let ell=floor(g/4),
D=2^ell and b=s−dim C−ell. For large s, b is positive and
b≤m−dim C. Choose b-dimensional Γ_b⊂Γ in K=C⊕Γ and a
linear projection P_b onto C⊕Γ_b equal to identity on that
subspace. Denote by π_C the original projection onto C,
so π_C∘P_b=π_C.

The untagged mask on lines and points with slope/abscissa in
K and intercept in C⊕Γ_b is
```
                      y=b_line+P_b(ax).
```
Use exactly the same random quotient-edge permutations as in
the full periodic cover: they depend only on
((a,π_C b_line),(x,π_C y)). Adding endpoints' D tags then
gives N=Q·2^(dim C+b)D=2^(m+s). Each left vertex still has
Q neighbors, so E=QN.

There are two consistent graph images. The projected mask is
a Γ_b-cover of the same randomized quotient D-cover, since
its residual intercept coordinate pairs via translation by
the projection of ax onto Γ_b. It is also an image of the
full connected physical mask from the periodic cover theorem
with a surjective vertex map (a,b_line,c)→(a,P_b(b_line),c)
and similarly on points; edge preservation follows from
linear P_b and π_C P_b=π_C. Therefore we can choose the same
random permutation assignment obeying the quotient rectangle
bound and the 6-cycle monodromy condition, and the projected
mask is connected. No additional probabilistic existence
estimate depends on b.

## 2. Exact identical tile and two-scale strict work

Fix a0,x0 and write a=a0+α, x=x0+ξ. Embed a local C-tile
with intercept holder γ∈Γ_b by
```
 b_line = γ+β+P_b(α x0),
 y      = γ+υ+P_b(a0 x0+a0 ξ).
```
Then y=b_line+P_b(ax) iff υ=β+αξ because αξ∈C. Every
specified output belongs to exactly one γ, determined by the
Γ_b component of b_line+P_b(α x0), and a0,x0 are determined
by the slope/abscissa cosets. All 2^b such tiles have exactly
the same quotient edge keys in local coordinates for any
fixed (a0,x0). Therefore the signed lifted tape, all D²
literal bank options, and the separate shared decoder have
the same fixed matrices in a batch as before.

The work dimensions change only in the log of batch columns,
from m−dim C to b. Their total outside exponent for a bank
decode is now q+ell+b = q+s−dim C ≥s, so using g≤2.1 s/F
the loss is at most (2371.25g+O(1))²/s<.394g+O(1).
The bank deficit .626g and matching shared deficit .098g
continue to hold because log_2 w≤.06g. The shared decoder's
available total outside exponent is the same q+ell+b,
with just d rather than q+ell in its row log. Thus all the
thin theorem aspect ratios and strict gaps are uniform in
units of **s**, which tends to infinity even when s=o(m).
The fixed coefficient Work does not use (m/s)-dependent
thin constants. Combine each coset-pair batch O(2^q D 2^b)
and the analogous matching arithmetic over all coset pairs.
This is strict O(E). Lifted private and overhead ledger is
as in the main theorem; g≥s/F yields the stated product count.

## 3. Comparator at any of the densities

The quotient randomization's rectangular estimate and its
layer-cake transfer apply unchanged to the Γ_b-cover. For a
physical rectangle of sides A_0,B_0 and dense call of rank R,
with per-edge lane cap h'=min(h,w), use R≥A_0 B_0, R≥A_0 h',
R≥B_0 h'. As in the original comparison,
```
      e_rect h'/R ≤ (1+16 ln N_quotient)/ln(1+D/w)
                  = O(m/s).
```
Indeed N_quotient=2DQ|C| and log(1+D/w)≥.19g−O(1) in base 2.
Per physical specified edge, row/column-lane projection
requires total cap at least w. Summing yields Ω(Ew s/m).
Independently the output flattening across all separately
charged dense calls forces E; combine the two. The classical
E w product upper therefore matches for every fixed s/m>0.
Ignoring the log ratio m/s when s=o(m) would overstate the
lower bound. Constant-density edge deletions preserve both
counts as in the full periodic cover, but need not preserve
connectedness.
