# D688. A structural obstruction to exact local trace-basis descent of the AG stencil

Private, scoped falsification of a proposed cost improvement, not a binary no-go theorem. D687 gives a large-square-field O(k)-term rigid coating. A tempting descent takes a binary extension E=F_(2^m) and at each rational evaluation site replaces its trilinear contribution by s binary coordinate terms via three independent additive banks of trace functionals. If k grows, literal k-wise independence forces the functionals within each site to be independent (and in particular s<=m). The desired proof would keep only low-degree Frobenius monomials, apply a one-point Riemann–Roch cubic-style relation, and keep O(k) terms. The following excludes that exact mechanism for every basis, including different bases on the three legs.

## Exact support obstruction

Take any nonempty banks (a_j),(b_j),(c_j) in E, each F2-linearly independent. The resulting local trilinear form is

    T(x,y,z) = sum_j Tr(a_j x) Tr(b_j y) Tr(c_j z).

Its unique reduced polynomial over E contains only terms x^(2^r) y^(2^s) z^(2^t), with 0<=r,s,t<m, and coefficient

    C_(r,s,t) = sum_j a_j^(2^r) b_j^(2^s) c_j^(2^t).

Let h=floor(m/2). At r=0 and s=h, the vector of weights a_j b_j^(2^h) is nonzero (each entry is nonzero). The Moore matrix with columns (c_j^(2^t))_(t=0,...,m-1) has full column rank over E by independence of the c_j over F2. It follows that C_(0,h,t)≠0 for at least one t. This holds regardless of how the A/B banks are chosen or normalized and is already enough to falsify the proposed low-degree stencil.

A trace monomial writes the cyclic Frobenius orbit of an exponent triple. Any cyclic rotation of the above nonzero monomial includes exponent indices separated by h cyclic steps (or by m−h steps in the other direction). Hence its largest index is at least h when placed in 0,...,m−1, and its total degree is at least 2^h. One cannot generate this monomial by adding trace monomials in other orbits: reduced polynomial functions on E^3 have unique coefficients for exponents strictly less than |E| in each variable. Thus any trace-orbit pole bound for this binary additive alphabet map has parameter tau>=2^h. Cancellations within an orbit do not help with the demonstrated *nonzero* polynomial coefficient.

## Why this fails the proposed degree-only AG descent

To obtain k-wise evaluation independence in D687's degree-only construction, use deg D >= 2g+k. To obtain an evaluation relation recovering the distinguished point by the same pole-count argument after binary alphabeting, the number of rational eval places must exceed tau deg D + 1. In an asymptotic fixed E family this would require a rational-places-to-genus ratio greater than 2 tau, even before paying the positive k term. But the Drinfeld–Vlăduţ bound is sqrt(|E|)−1 = 2^(m/2)−1, strictly less than 2·2^h for both even and odd m. Thus no binary alphabet map with *locally independent* component functionals can meet this proof's numerical margin. The obstruction is not an argument against AG constructions that use a smaller actual twisted-products subspace rather than the degree-only bound, nonlocal encodings, different local rigidity lemmas, or general binary linear-cost coatings.

Related primary literature: [San-José, arXiv:2609.08203, §§4–5](https://arxiv.org/abs/2609.08203) uses alphabet reduction preserving suitable quantum-code overlaps and controls system distances **modulo an inner adjoint kernel**. A local kernel vector of small support is harmless in that quotient but fails the *literal individual factor* k-wise condition here. This note does not criticize that different code construction. The Drinfeld–Vlăduţ bound and GS regime are referenced in [García–Stichtenoth](https://doi.org/10.1006/JNTH.1996.0147).

## Cross-check and scope

Before the formal Moore argument, a separate exact C++ check tested 3,031,552 pairs of normal generators modulo common Frobenius rotations at degrees 8, 10, 12, 14. For a fixed pair, each forbidden frequency supplies one linear trace constraint on the third generator; the constraints span the full extension at every pair. No candidate survives. See audit_D688_normal_basis_binary_descent.cpp and audit-D688-normal-basis-binary-descent.log. The census is not needed for the argument and does not by itself exclude general bases. D687's large-square-field theorem is unaffected. No publication.
