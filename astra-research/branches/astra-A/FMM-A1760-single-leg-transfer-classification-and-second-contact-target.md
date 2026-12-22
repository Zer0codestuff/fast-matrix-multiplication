# A1760 — Exact one-leg transfer classification for the reciprocal four-product shell

Let E be the physical four-product tensor in A1710, with shared vectors a,b,l. Among all shifts with the other two factors fixed to their shared rays (one arbitrary free factor), the complete ordinary characteristic-zero classification is:

* E + a b w has rank 4 exactly when w=t d with t≠−1. Otherwise it has rank 5.
* E + a w l has rank 4 exactly when w=s y+t(z−b) and s,t≠−1. Otherwise it has rank 5.
* E + w b l has rank 4 exactly when w=0. Otherwise it has rank 5.

The transfers already physical in A1724 use only the first line. The second line exposes a distinct possible two-parameter construction if the width-21 tensor T can be made to contain one term with paired factors a,l. This is a genuine constructive target, not a rank-152 witness.

## Exact paired-slice calculation

Work in A basis x,p,q,a, B basis y,z,b, C basis c,l,d. In a combination of the four A slices with coefficients X,P,Q,A, the B×C matrix of E is
```
[X+P−A, X, 0;
 −A,    −P, Q−P;
 A,      P, P].
```
Every shift inside E's three marginals leaves the four A slices independent, by A1711. Therefore rank≤4 is equivalent to the rank-one matrices in this literal four-dimensional slice space spanning it. Use the projective charts A=0 and A=1.

For the first line write w=α c+β l+γ d. When A=0 the only rank-one rays are X and Q. In A=1, the z,c pivot is -1. Writing κ=1+α, rank one requires the row y to be −(X+P−1) times row z, and row b to be −κ times row z. The invisible y,d imposes (X+P−1)(Q−P)=0, and the remaining conditions are
```
X=(X+P−1)P,   P+γ=−κ(Q−P),   β=αP.
```
Hence the only possible p-coordinates are P=1 under X+P−1=0 or P=−γ under Q=P. Spanning four dimensions requires distinct P in the A=1 chart, excluding γ=−1; then β=α and β=−αγ force α=β=0. For α=β=0 and γ≠−1 both branches have solutions, and their different P-values, with X and Q, give a rank-one slice basis. This includes the explicit A1723 family.

For the second line write w=s y+t z+δ b. A=0 again gives only X,Q. In A=1 the same pivot forces Q=0 and δ=−t, and the first equation becomes X+s=(X+P−1)(P−t). The branch X+P−1=0 gives P=1+s, X=−s. The branch Q=P gives P=0 and (1+t)X=t−s. Distinct p-coordinates require s≠−1, and solvability of the second branch then requires t≠−1. These conditions suffice. This yields an explicit rational CP construction by recovering the A coefficients against the four indicated paired dyads.

For the third line write w=α x+β p+γ q+δ a. A=0 permits X (only if α=0) and Q (only if γ=0); there are no other rays. In A=1 the z,c pivot gives Q=0, X=(X+P−1)P, and αX+βP+δ=0. The two possible rays are X=0,P=0 or X=0,P=1; they require δ=0 and β+δ=0, respectively. All four needed rays thus occur only for zero shift.

The outside components do not give extra solutions. For a b w or a w l with an outside component, any rank-one slice with A≠0 would have, respectively, a nonzero outside column on row b only or a nonzero outside row in column l only. The nonzero z,c entry prevents rank one. The four A slices remain independent already in their unchanged fixed entries (alternatively project back to E with the outside component sent to zero). For w b l with an outside A component, the outside contribution has paired dyad b l, which is not in the original paired slice space: making every other entry zero in the displayed matrix forces X=P=Q=A=0. The A flattening then has rank 5. All rank-five upper bounds are the original E plus one product.

## Constructive consequence and falsification test

To expose a,l in T, project T in A along a. For any width-20 quotient formula with paired columns D_j, an exact width-21 lift containing a paired l is possible precisely when the original a slice lies in the span of the D_j and (B_T\otimes l), with (B_T) the physical middle marginal of T. This is an exact rational linear test; changing other A coefficients accounts for the D_j. On success the achieved width-21 lift and its new two-parameter transfers must be checked in all physical coordinates. This is different from our earlier unsuccessful search for a quotient of width 19.
