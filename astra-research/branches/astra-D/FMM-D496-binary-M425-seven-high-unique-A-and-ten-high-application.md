# A clean 13D stripe with unique A atoms has at most eight candidate high lines

Suppose L'⊂F₂⁴⊗F₂⁵ is rank-one generated of dimension13, its clean high diagonals span the 7-dimensional quotient, and it has no repeated actual A ray among its rank-one atoms. The catalogue has 13,14,or15 points. The D470 complete exact quotient search adapts to seven high lines, physical rank13 and combined rank20 (other tests, GL4 orbit normalization, and catalogue verification unchanged). The D494 runs give:

| Atom count | All seven-line selections | GL4 orbits | Leaves with exact physical ranks | Exact catalogue matches |
|---|---:|---:|---:|---:|
| 13 | 170,544 | 1,119 | 289 | 0 |
| 14 | 1,184,040 | 1,061 | 258 | 4 |
| 15 | 6,724,520 | 517 | 16 | 2 |

For each of those six matching catalogues, enumerate all A lines {a,b,a+b} and test whether the three actual B rays sum to zero. This includes even clean high lines whose diagonal may vanish in the quotient. The four size-14 catalogues each have seven total candidate lines. The two size-15 catalogues have seven and eight. Thus at most eight unordered geometric high lines occur in this unique-A case. Because each individual line has unique actual B factors, its three actual wrong tag dyads are uniquely determined. No mathematical claim of uniqueness of the six catalogue orbit representations beyond complete coverage of the original line-subset orbits is needed.

## Application to d20 ten highs, no mixed or orthogonal

For the residual (22 compatible,0 orthogonal,0 mixed,10 high), suppose the full physical ghost cleanup has dimension thirteen (E-dim2), with unique A rays among its actual rank-one atom catalogue. The three enlarged palettes have aggregate dimension≤14 by adjoining at most one literal ghost per color, so their total physical overlap is at most one. Two high slots using the same unordered geometric line can differ only by a permutation of its three actual wrong tag dyads among the fixed colors. Any nonidentity permutation moves at least two distinct physical dyads, assigning each of them to two palette coordinates. Their resulting two relation vectors are linearly independent (for the same pair of colors the tag dyads themselves are independent, and for different pairs their supports differ). This contradicts the at-most-one total overlap. Hence each unordered line can supply at most one high slot. There are ten high slots but at most eight lines. Therefore this E-dim2 placement must have an actual duplicate A fiber if it is possible. E-dim3 (physical dim14) and the repeated-A dim13 case remain open.

Exact sources/logs: binary425_D494_seven_high_unique_A_complete_quotients.cpp and binary425-D494-catalogue-{13,14,15}.log. Run with argument 13, 14 or 15; for each printed exact catalogue parse its A:B pairs and enumerate the thirty-five binary A lines as above. This is a geometric result, not a rank32 solution or an unrestricted lower bound.
