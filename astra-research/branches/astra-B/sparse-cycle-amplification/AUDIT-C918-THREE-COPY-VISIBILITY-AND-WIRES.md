# C918 three-copy intrinsic ceiling independent analytic audit

Result **PASS in stated scope**, for C-FMM-918-three-copy-affine-mask-spectral-ceiling.md.
The continuation's bound concerns asymptotic rank and consequently
ordinary/geometric border rank, not coordinate-preserving covers
or an assertion that the massive gap to constructive width is sharp.

- Each site is L in its designated copy. In both other copies its
  role P or E contains the exact center point (including ordinate).
  Thus the two center keys needed by its prescribed weight are
  visible in its own local basis label. Of the original copies the
  same two centers being equal across selected blocks forces the
  remaining abscissa to agree, by the integer sum plane. A
  nonvertical line cannot contain two different points on that
  vertical, so remaining ordinate must agree as well if a variable
  is shared. Thus distinct chosen tuples give disjoint local
  variables across all three sites, preserving direct-sum blockhood.
- Before a weight deformation one could mix variables from other
  blocks. The actual displayed integer weights sum term-by-term to
  \((k_1+k_2+k_3-s)^2\); all original monomials have nonnegative total
  valuation, exactly the selected center tuples have valuation zero,
  and they retain coefficient one. This argument uses ordinary
  integer exponents, so coefficients such as 2 in the Laurent
  weights do not vanish in characteristic two. In the generalized
  t-copy decomposition each pair of missing-key coordinates is
  seen together at some site since each coordinate is missed by
  only one of the three sites. Sum-of-squares expansion can thus
  assign every term to a legitimate local exponent.
- In the cyclic list every copy's two edges share its designated L
  and there is exactly one Q-wire and one w-wire on each pair.
  In the transitive list pairs have combined dimensions
  \((Q^2,Qw,w^2)\); no switch of E/P roles changes the center
  visibility. The pigeonhole plane has at least \(Q^3/(3Q-2)\)
  key choices times \(Q^3\) ordinates, hence >Q⁵/3 disjoint
  identical blocks.
- Laurent weights give a degeneration with invertible scaling at
  every nonzero parameter and polynomial coefficients overall, so
  geometric border rank cannot increase at its constant term.
  Asymptotic rank also cannot increase (constant extraction after
  powering costs polynomial overhead for fixed Q,w); furthermore
  asymptotic rank is at most geometric border rank over the
  algebraic closure, by the same coefficient-extraction framework.
  Additivity for identical direct summands is the spectral
  property, not general ordinary-rank additivity.
- The [primary rectangular theorem](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf)
  states the all-field exponent law in Theorem 1 and gives the
  spectral-triangle implementation. For \(a=2,b=1+\alpha,c=2\alpha\)
  on the stated interval, \(c>ab/(a+b)\); the rectangular exponent
  is \((\alpha^2+4\alpha+1)^2/[4\alpha(1+\alpha)]\). Add the
  \(5/3\) center contribution after taking a cube root. The threshold
  polynomial \(a^4+8a^3+2a^2-8a+1\) and its positive derivative on
  [.75,1] follow directly. No claim made here about independently
  re-proving the public exact rectangular exponent.
