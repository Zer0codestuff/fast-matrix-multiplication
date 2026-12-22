# C1143. Bounded Type-II exact-rank numerical falsification pilot (negative, not proof)

Repro: VECLIB_MAXIMUM_THREADS=1 python3 scout_C1143_octonion_type2_incident_als.py --trials 12 --steps 500. JSON SHA-256 ec4cd3b72fef3f299ceee5694edd2c5362ec95acb8d4ec15ed7f5ccc028d4090. Exact integer targets are C1135's two canonical Frobenius forms, support 21/27 respectively. The three socle contractions equal the same rank-one unit-quotient form. Fully incident CP-ALS fixes the socle row of the first two factors to one and leaves the third to encode term weights; it reports the minimum relative socle ratio to detect drift towards a forbidden zero, and actual summand norms to detect diverging approximate tapes.

| target | terms | incident chart | best Frobenius residual among 12 starts |
|---|---:|---|---:|
| Type II | 17 | yes | .1338932 |
| Type II | 17 | no | .0626324 |
| Type II | 18 | yes | .1258893 |
| Type I | 17 | yes | .1025916 |

The 17-incident Type-II best candidate already has largest term norm ~13198 and minimum relative socle ~4.50e−4; no numerical candidate suitable for exactification exists in this run. Even the 18-term chart failed at this budget, so this is not numerical evidence for an unrestricted rank bound. Later C1144/45 proves the 17-incident Type-II exclusion analytically, independently of this pilot.
