# Pair contacts and pair-span elimination on the full fixed-input charts

On every regular complex parameter of the explicit D881 fixed-input DPS48 chart,
each of the three factor palettes has 48 distinct projective rays, and all three
paired-factor spaces have dimension 48. Same for the reflected chart D883. In
particular, **no member of either regular chart admits a standard equal-factor flip
or first removal by a linear dependence among paired factors**. This does not exclude
more general simultaneous replacements, singular boundary points, or other
families of length48.

* `scout_D884_fixed_U_contact_loci.py` checks all 1128 unordered pairs in
  each moving leg. Every pair has a 2-by-2 minor that is a nonzero constant
  times a product of the five pole factors after normalization by pole units.
  The fixed U has 48 distinct rays (checked separately from its explicit base factors).
  No Groebner case was necessary. Output `scout-D884-fixed-U-contact-loci.json`
  SHA 831f32dc10c27d362ba6339fb0e706f85295da343511e4331bb6d861d078b88b.
* `verify_D884_localized_pairspans.py` forms all three 256×48 paired-factor
  matrices over the localized polynomial ring Q[x,y,D^-1]. For each matrix,
  it finds 48 sequential unit pivots by sparse column elimination with exact
  integer/rational polynomials. Division is only by a rational constant and
  powers of the five linear poles. Each updated column is a unit multiple
  of itself minus a multiple of the pivot column; previously cleared rows stay
  zero; each step preserves column independence in every specialization D≠0.
  Stored pivot sequences in `verify-D884-localized-pairspans.json`
  SHA 792121e1ffca0b9be6c423484d74ca550001721512c7a786c9b3f108b989931a.
