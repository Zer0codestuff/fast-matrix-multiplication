# Erratum | A1449 rank inference withdrawn; A1435 needs repair
The recorded one-mode coloop incidences are correct. It is false that removing a term with a coloop in only its own factor mode must lower tensor rank by one, even if the given stock has independent pair dictionaries in all three modes. Substitution can leave a correction in the residual. Do not use any of the A1449 rank implications, or the charges in A1435 that use the same moment of the projected mode. A1291's pair-projection bound is valid: its lost dimension is of the opposite slice axis, not of a projected mode.

Explicit counterexample. Let a,d,e independent, and b1,b2 and c1,c2 bases. Put T0=d b1 c1 + e(b1 c2+b2 c1), whose rank is 3 (invertible slice plus a normalized nonzero nilpotent rules out rank 2). Put T=T0+a b1(c1+c2). Then
T=(d+a)b1c1+(e+a)b1c2+e b2c1
has rank 3, not 4. In the alternate four-term stock
T=(d−e)b1c1+e(b1+b2)(c1+c2)−e b2c2+a b1(c1+c2)
the last a is a coloop in mode A and direct inspection shows the paired dictionaries have all four columns independent in every mode.

The positive two-mode scalar peels of A1411/A1432/A1441/A1444 are unaffected: the other isolated mode allows projecting away the substitution correction. The actual physical witnesses and all envelope stability calculations are unaffected. A1435's exact projections/dimensions remain correct but are not enough for its claimed width-21 rank.
