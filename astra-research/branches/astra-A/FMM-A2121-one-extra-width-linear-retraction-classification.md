# A2121 — Classifying every linear retraction from n×n×(n+c) to n³ when c<n

This gives a structural reason to stop re-scanning projections of the
same 6×6×7 parents, and identifies the first new geometry at width eight.
It is not a rank lower bound for 6³.

## Setup and claim

Over any field k, let n≥2 and 0≤c<n. Set V=k^n⊗k^n and
W=k^n⊗k^(n+c), identified with n×n and n×(n+c) matrices by rows.
Consider any k-linear Φ:M_n→M_n, E:V→W and D:W→V such that

    D((Φ(A)⊗I)E(B))=(A⊗I)B                    (∀ A,B).

These are arbitrary three-factor linear restrictions, not necessarily
coordinate projections or equivariant maps in two of the modes.
The untouched-size input map Φ is invertible: a kernel element makes
all its true product slices zero. Invertible target-side GL_n gauges
permit us to assume Φ=A, as proved below. After normalization DE=I.

There exist **nested** k-subspaces S₀⊂S⊂k^(n+c) with

    dim S=n+d,  dim S₀=d, 0≤d≤c,
    U=span_{A,B}(A⊗I)E(B)=k^n⊗S,
    W∩ker(D)∩U=k^n⊗S₀.

On U, D is I_n⊗π for a quotient π:S→k^n with kernel S₀; E equals
I_n⊗e plus an *arbitrary* map into k^n⊗S₀, for any section e of π.
On a complement of U, D can be arbitrary. Conversely any such nested
construction gives the required identity. Hence for c=1 **one of** E,D
is physically rigid with one common coordinate-axis map, and only its
opposite may be completely nonuniform. For c=2 the new chart has
0<d<c, necessarily d=1, with independent upper/lower slack directions.

## Proof

1. Contracting along A, the rank of the target slice is n·rank(A)
   while that of the source slice is (n+c)·rank(Φ(A)). Restriction cannot
   raise slice rank. Therefore Φ⁻¹ maps any nonzero rank-one matrix to
   rank one because n+c<2n. We recall the elementary linear preserver
   argument, requiring no restriction on field size: every linear
   subspace of rank ≤1 matrices lies in a fixed-left or fixed-right
   factor space, since two dyads with independent lines on both sides
   have rank-two sum. Thus the image of each n-dimensional maximal
   fixed-left or fixed-right space is one of these maximal spaces. Two
   distinct spaces of the same ruling meet trivially; opposite rulings
   meet in a line. An invertible linear map therefore either preserves
   both rulings or swaps them (and maps every member of each ruling to
   the same ruling). Gauge the images of the n coordinate lines in both
   rulings to coordinate lines; the resulting map sends each matrix
   unit E_ij to λ_ij E_ij. The gauges are legitimate: their axes form
   bases because the original direct sum of n coordinate ruling spaces
   maps to a direct sum of n such spaces. Applying rank-one preservation
   to (e_i+e_j)(e_k+e_l)^T shows λ_ik λ_jl=λ_il λ_jk for all pairs.
   Consequently λ_ij=u_i v_j. Applying this to Φ⁻¹ yields either
   Φ(A)=PAQ or Φ(A)=PAᵀQ for invertible P,Q.
2. The P,Q can be absorbed as invertible *target* gauges so do not
   change the count on a fixed source tape: substitute A'=PAQ,
   B'=Q⁻¹B, Y'=PY in the first case, or A'=Qᵀ A Pᵀ, B'=P^(−T)B,
   Y'=QᵀY in the transpose case. The map into the untouched source
   factor is now A' or A'ᵀ, and only the other two maps are rerouted.
   In the transpose case, after dropping the primes, set Q₀=E D. Then
   
       D(Aᵀ⊗I)(I−Q₀)(Bᵀ⊗I)E=(BA−AB)⊗I_n.
   
   The left operator has rank ≤cn since DE=I and rank(I−ED)=cn.
   An invertible commutator exists in every characteristic for n≥2:
   for width 2 use [E12,E21]; for width 3 use
   A=E23+E32, B=E13+E31+E32 (integer commutator determinant −1).
   Their block direct sums cover every n. The right side consequently
   can have rank n²>cn, contradiction.
3. For Φ=A, block compression gives
   D(A⊗I)(I−Q₀)(B⊗I)E=0 for all A,B. Put
   U=span_{B}(B⊗I)E(V), invariant under M_n⊗I. Then
   U∩ker D=(I−Q₀)U, also invariant by that equality. Every invariant
   subspace W₀⊂k^n⊗k^(n+c) is exactly k^n⊗S' for some S': apply each
   matrix unit to isolate and transfer its coordinate-row entries.
   Hence U and U∩ker D give the claimed nested S,S₀. From D(AE)=A
   and D(A(U∩ker D))=0, D|_U is M_n-equivariant; checking all E_ij
   shows it is I_n⊗π. Rank-nullity using DE=I gives dim S−dim S₀=n.
   E factors through U and is a section of this D|_U, yielding the
   claimed expression and converse.

## Implication for the completed 667 binary searches

For n=6,c=1,F₂, a fixed exact 667 tape can be restricted only by one
rigid cut and one opposite-bank change, up to invertible target gauges
that preserve all product counts. If D is rigid, its quotient has
kernel one of the 127 physical nonzero lines; if E is rigid, by duality
its image is one of the 127 hyperplanes. Choosing different bases of
those subspaces induces invertible target gauges; one representative
per line/hyperplane is therefore complete. A2090 exhausts 5,080 such
charts from 20 explicitly specified KW-parent tapes and allows all
alterations of their opposite coefficient banks in each chart (which
is at least as permissive as any linear restriction). It certifies
minimum width at least 154 for that model. Consequently no direct
linear restriction of **any** of those 20 tapes can produce <=153 over
F₂ by any choice of three factor maps, without additionally changing
unrestricted coefficients on both effective paired axes *afterward*.
It is consistent with the previously found exact 153 after genuinely
changing the paired bank via the A2029/A2031 flips.

Over Q only specified charts were counted; the theorem holds over all
fields but it does not turn a finite F₂ chart census into a rational
one. The hypotheses do not cover c≥n or non-linear restrictions.

## New construction to try

For n=6,c=2, choose a length-eight flag S₀⊂S with dim(S₀,S)=(1,7),
and complementary one-dimensional exterior V₀. B (the section) can
change arbitrarily into the internal slack S₀, and W (the output bank)
can change arbitrarily on *the distinct exterior* V₀. All changes are
simultaneously exact and need neither gauges linking the two choices
nor repaired coefficients. For a fixed binary flag, a term can be
killed by either bank's affine zero constraints. Optimize their union
without double counting, then re-encode by actual paired kernels.
This d=1 chart was not included in the old uniform 668 projections.
