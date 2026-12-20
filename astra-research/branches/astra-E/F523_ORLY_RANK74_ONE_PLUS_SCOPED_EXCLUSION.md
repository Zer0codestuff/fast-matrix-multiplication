# Complete finite one-plus/flip dyad check on four 2×6×8 seeds

Local exact constructive branch, no global lower or better upper. Uses the first four pinned seeds of F510-ORLY-PLUS-PUBLIC-LEAF-SEEDS.txt: Orly rank74, integral A-collision version rank74, the catalogued rank75 Kauers–Wood and Stapleton schemes (provenance JSON F510). The checker verifies each seed's 9,216 integer Brent entries before scanning.

For each ordered unequal pair of slots and each possible shared leg, the program scans both split signs, both choices of flip orientation, both variable legs, and both ±1 flip signs. Only exact integer moves whose changed terms stay within the bound 8 before and after the elementary pivot are included. Dropped nonactive factors and proportional dyad cleanup are exact. After the move the program checks all three pairspans of the primitive integer schemes. Full rank modulo 2 implies full rational rank by the integer minor test, and excludes deleting a slot by changing only the third factors while these primitive paired factors are kept. This replay has no hash deduplication. No claim is made for different coefficients, a second plus, simultaneous changes in paired factors, or rearranging the dyads beyond the given integer moves.

Per seed (accepted constructions, three pairspan probes, minimum rank):
- Orly: 259,296 / 777,888 / 74.
- Integral A-collision: 258,688 / 776,064 / 74.
- Public Kauers–Wood: 266,048 / 798,144 / 75.
- Public Stapleton: 266,048 / 798,144 / 75.

All 3,150,240 pairspans were full already modulo 2; no rational-reconstruction ambiguity occurred. Reproduce with F523_one_plus_no_hash_replay.cpp and its four local logs. This is a finite no-73 scouting result; it is not evidence that rank73 cannot exist elsewhere.
