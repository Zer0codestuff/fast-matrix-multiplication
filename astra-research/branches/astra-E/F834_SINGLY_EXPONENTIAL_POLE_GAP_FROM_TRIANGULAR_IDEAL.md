# F834. Singly exponential effective pole gap via the triangular rank ideal

Private quantitative continuation of F826, C1054 and F832. C1055 independently established a uniform but much smaller gap via tropical Gröbner cones. The local mixed-jet reduction gives a shorter direct proof and a singly exponential constant, without a tropical lifting theorem or field-specific bad-prime analysis. Still no global border bound for full width eight.

For fixed even t, set r=3t, N_t=3^(12t²+6t+2). Every saturated Laurent arc over an algebraically closed coefficient field (any characteristic), with primitive maximal pole P and positive approximation order m, satisfies

    P/m ≥ 2 N_t/(2 N_t−1) = 1+1/(2 N_t−1).

For t=8 one can take N_8=3^818. This number is tiny in effect, but substantially larger than the double-exponential tropical estimate; it is not a practical exclusion for realistic high-pole arcs. The geometric no-threshold input is C1054 including its earlier reductions.

## 1. Regular jet on a single-cross type

Use F826 P≥m. If P≥2m the displayed inequality is automatic. Otherwise take d=P−m, L=ceil(P/2), so d<L. By F832 the weighted full-width lattice gauge and scaling leave a decomposition with all factor entries regular. Modulo eps^L its value is

    eps^d M_t + Δ(eps)

where Δ is confined to one fixed cross from an extreme width subspace L_low to a disjoint L_high (including possible neutral widths). Precisely, the Smith exponents lie in [0,P]; any original error that survives through order L−1 after the scaling has width gap ≥P−L+1>P/2. All such edges run from the single low interval w≤L−1 to the disjoint high interval w≥P−L+1. No regularized error is silently dropped outside that modulus. This includes P=m (d=0) although it is already excluded directly.

## 2. A fixed cubic ideal and a regular evaluation

Introduce 3t triples of factor coordinates and a scale z. For each tensor entry OUTSIDE the fixed cross write the equation that the sum of those simple products equals z times the corresponding entry of the native tensor. There are no variables or equations needed inside the cross. Every equation has total degree ≤3. If this system has any solution with z nonzero, rescale one leg by z^(-1); the result is an ordinary rank≤3t algorithm for M_t plus a single-cross width perturbation. Its projected wedge generic rank is 6t (width triangular with native invertible diagonal off D), so it would be exact rank3t, denied by C1054. This holds for every choice of low/high/neutral dimensions, including zero cross (F794 suffices there).

For the explicit variable count we may remove two redundant coordinates of every term in the regular jet under consideration. Choose a common short test functional nonzero on each primitive short residue (possible over the algebraic closure, after a bounded scalar basis choice if desired). Normalize that functional to 1 by a unit and absorb the scalar in a long factor. Each regular first long factor may then be made primitive by removing its common uniformizer power and multiplying the other long factor by that power; both remain regular. Fix one of its nonzero pivots mod eps to 1 and absorb that unit as well. This gives affine linear eliminations of one short and one long coordinate per term; polynomial degrees remain at most three. The no-point-with-z≠0 assertion remains valid in every such chart, without a genericity assumption on points of that chart. The prime field coefficients are not required: degree bounds work over each residue field, with a uniform number of variables. Include one Rabinowitsch variable u and equation 1−uz=0. Total variable count is 3t(4+4t−2)+2=12t²+6t+2.

## 3. Effective certificate and the valuation bound

The resulting affine cubic system has no common zero. By the sharp effective Nullstellensatz of Kollár (see his primary https://ems.press/journals/jems/articles/105, and the explicit characteristic-free max{3,d}^n bound in Sombra's introduction https://arxiv.org/abs/alg-geom/9610006), there is a certificate 1=Σ g_j f_j in which each g_j has degree ≤3^(12t²+6t+2)=N_t. Substitute u=z^(-1), making the last equation vanish. Clear denominators by multiplying by z^N_t. This gives an identity z^N_t=Σ h_j f_j in the polynomial ring without u (any excess powers of z harmless). Neither construction nor bound depends on which cross or primitive pivots were selected.

Evaluate this identity on the regular jet's entries and z=eps^d. The coefficients h_j are polynomials in regular elements and each imposed off-cross equation vanishes to order≥L. Therefore N_t d≥L≥P/2. Rearrangement gives P/m≥2N_t/(2N_t−1). All operations take place over an equicharacteristic DVR/its algebraic closure, preserving the degree bound and arithmetic exactness. This is a quantitative obstruction only: it leaves ample higher-pole regimes and does not disprove geometric border 3t.
