# Two-seed unit-chart completion: no 2-integral two-row free-leg elimination

The exact GF2 replay `F550_two_adic_unit_two_flip_dyad_completion.cpp` follows the two rank74 ⟨6,2,8⟩ seeds of the F540 chart. This is a finite reduction chart for 2-integral unit coefficients/ratios with all intermediate factors live modulo 2; not an unrestricted rational chart, nor a tensor-rank lower bound.

After one plus and the prescribed distinguished-pair flip, every retained 75-term binary state has all 75 pair factors independent in each leg. After one more allowed raw flip every retained state has pair rank at least74 in all legs. The tracked Gaussian null relation is unique when rank74. An arbitrary 2-integral update of the remaining leg, with paired legs fixed, reduces to an exact binary update in this kernel. Two distinct nonzero original opposite rows can become binary zero only if their indices both occur in the unique null relation and their original binary vectors coincide. This was checked exactly with the GF2 null mask; `removable2=0` for each seed.

| seed | first raw | first nonunit/dead | second raw | second dep | minimum second pair rank | removable pair |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 32,412 | 0 | 140,592 | 64,824 | 74 | 0 |
| 1 | 32,412 | 12 | 206,856 | 64,800 | 74 | 0 |

Second dead counts zero in retained first branches. Exact log `F550-TWO-ADIC-UNIT-COMPLETION.log`. States with even intermediate factors, nonunit ratios, denominators divisible by two in the final update, or changes in more than one free leg are not certified by this test. No rank73 witness found.
