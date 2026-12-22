# Exact small interfaces for the uniform sheet-cover constructor

This finite replay is deliberately **not** a benchmark of the
large r0=2^16 S-unit supply or a substitute for the primary Hess
and Poteaux–Weimann complexity theorems. It checks portions of
the representation and conditional sampler that were new to
the uniform Word RAM note.

* In the original small r0=2 triangular field with
  (y^2+y=t^2/(t+1)), (z^2+z=y^2/(y+1)), reduce products
  exactly over (mathbb F_2(t)) on basis (1,y,z,yz).
  The separator scan first sees rank 2 for c=0, then rank 4
  for (y+c z) at c=1. Solve for its actual primitive
  equation and scale by a common polynomial denominator to
  obtain a monic integral equation. All 152 scanned
  full-degree point tuples over F8/F32/F128 satisfy this
  scaled equation exactly on the affine chart.
* At the lower (y)-level, (	heta=(t+1)y) is the
  finite integral generator. Its sole possible index prime
  is t+1 by its discriminant, and neither
  ((	heta+c)/(t+1)), c=0,1, is integral there (the branch
  is totally ramified, v(theta)=1, v(t+1)=2).
  At infinity (t) has pole order 2, (y) order 1, so
  (t^{-1}y) has valuation 1 and gives the local
  Eisenstein integral basis. The explicit test of
  (L(2P_0+5P_infty)) with (P_0=(0,0)), and its other
  split branch (P_1=(0,1)), enumerates its 128 elements,
  consistent with genus one and degree seven. Pole
  parity at infinity prevents cancellation; the two
  t-adic constraints at P1 come from the correctly
  normalized theta branches modulo t².
* For D=3 enumerate all 6^6 independent edge permutations
  on the six-edge cycle. The 15,552 tuples whose holonomy
  is a D-cycle agree **exactly**, as a set with uniform
  multiplicities, with sampling the first five uniformly,
  sampling a uniform D-cycle, and solving the last one.
  This verifies the actual conditional sampler rather
  than assuming that a forced cycle leaves all six cover
  permutations unconditioned.

Run `python3 replay_rr_uniform_geometry_and_holonomy.py`.
The hashed summary is
`RR-SUNIT-UNIFORM-GEOMETRY-AND-HOLONOMY-REPLAY.json`
(13cf494e6fb7849d9f99b8aff5030a92204f1bc6cd70ad1d53deb604a979e124). The finite ring-tape and sheet replays
are the separate periodic cover and arbitrary Γ fixtures.
