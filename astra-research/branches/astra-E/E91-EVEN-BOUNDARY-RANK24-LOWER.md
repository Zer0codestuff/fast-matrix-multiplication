# Even LITA boundary packet: unrestricted rank at least 24 (upper 26)

For a fixed ordinary label i=2 at N=32 and N=34, the 26 native boundary
products restrict to a 15-dimensional coordinate space each mode. The
first four cyclic triples have one independent nuisance coordinate per
orbit, never repeated on either other leg and absent from the last 14
products. The first factors of those four orbits together with the
11-space of all non-nuisance factors have independent span 15; their
four associated dyads are independent. These are exact rational
calculations on the pinned source, replayed by E93_even_boundary_iterated.py.

Apply four standard substitutions on each of the three legs: choose
four rank-one terms spanning the nuisance coordinate quotient, project
along them, and preserve the ordinary 11-space pointwise. When the
remaining legs are processed, the four independent nuisance slices
have not changed because their two associated factor vectors belong
to the preserved spaces. This eliminates at least 12 original terms,
leaving the last 14 terms plus corrections on the twelve nuisance
terms with arbitrary vectors replacing each nuisance factor.

The best exact asymmetric projection found by E91 preserves all 11
ordinary coordinates on the first leg; it quotients by the span of
all 8 known non-nuisance dyad endpoints on the second leg (dimension
of the quotient 5); on the third leg it quotients by endpoints
0,2,4,6 (one endpoint from each canonical cyclic triple at slot0,
dimension of quotient 7). The 12 potential corrections each have one
of their known factors in the appropriate quotient kernel. Note the
eight endpoints are ordered by cyclic triple slot then leg 1,2.
E93 checks each correction individually in Q, including source
scalings, rather than assuming cyclic compatibility.

The projected tensor has shape (11,5,7). Use the 5-dimensional axis
first and the 7-dimensional axis next. The degree-3 Koszul
flattening has exact modular rank 45 over F_10000019 at both tested
dimensions. The prime does not divide the denominators used; the
nonzero minor certifies rational rank at least 45. A rank-one term
contributes matrix rank 4 = C(4,3) to that flattening, so at least 12
products survive. Thus original unrestricted rank is ≥12+12=24.
The bound also holds over any extension of Q, since the nonzero
minor is rational. No outcome is claimed for arbitrary boundaries,
nonlocal compression, or the whole FMM decomposition.

Files: E91-EVEN-BOUNDARY-ASYM-n34-i2.json, E93-EVEN-BOUNDARY-ITERATE-n{32,34}-i2.log.
The replay deliberately does not require the many unsuccessful projection
tests in E89, E90 or E91.
