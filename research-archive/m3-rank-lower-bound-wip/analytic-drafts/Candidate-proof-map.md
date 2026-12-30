# Candidate proof map for the ordinary rank lower bound

**Analytic work in progress, not the final Lean theorem.** All local claims below have their stated mathematical or formal status. The independent analytic review of the proposed chain is not a substitute for checking the complete integrated theorem.

## Reduction and exact tape

Assume a decomposition of 3 × 3 multiplication with at most 21 products. Ivanov's known all-field theorem forces its length to be exactly 21, including after any field extension. Use cyclic matrix factors U_i,V_i,W_i with the literal coefficient identity
\[
\sum_i U_i[p,q]V_i[q',s]W_i[s',p']=\delta_{p,p'}\delta_{q,q'}\delta_{s,s'}.
\]
No factor is zero, and each bank of held simple pairs is linearly independent; a dependence would permit a shorter tape. Work in an algebraically closed extension. Among all extensions and exact tapes of length 21 choose one maximizing the total number of actual atoms in the three cyclic orientations. This is a maximum of a bounded set of integers, not three separate maxima. It remains maximal after further extensions.

An actual atom is the support of a physical nonzero rank-one test whose literal coefficient word has exactly three nonzero entries. The native slice has rank three, so the three held factors lie in their prescribed physical pointbanks and form reciprocal frames. In each orientation distinct atoms have disjoint support; shared support would identify both native physical axes. The strong physical point capacity is three; the physical plane capacity is eight. These are separately checked local lemmas. Every three distinct same-orientation axes must be independent.

A held-pair replacement is exact: if D=Σc_i U_i⊗V_i is a nonzero simple pair and c_j≠0, replace the j-th pair by D and W_j by W_j/c_j, and for i≠j replace W_i by W_i−(c_i/c_j)W_j. A replacement outside the old same-orientation atom supports preserves those supports. Opposite supports agree away the replaced index; native rank three and exclusion of support four force their original support to remain exact. The total maximality condition can thus forbid an increase of the atom count. The later odd-matching two-label shear has an even more direct preservation proof (see the plane-guard chapter).

## Native capacity and first/second conductor route

The verified foundations include the rectangular hyperplane mass bound 14, the sharp physical point and plane capacities, literal span-three capacity five, and weak ordinary span-four capacity seven. Full physical pointbank augmentations of dimensions four, five and six obey respectively 5, 8 and 10 label bounds. Do not confuse these with arbitrary coefficient spans.

There was a strictness issue in the earlier sharp ordinary span-four argument: starting with 14 terms and cutting three leaves 12, whereas the old commutation guard required fewer than 12. That route is not used. The repaired reduced dependency chain uses weak ordinary four ≤7 and fullpoint capacities where necessary, and an independent alternative sharp-four analytic proof has been audited. No strict conclusion is taken from the invalid equality-14 argument.

The conductor proof aims to exclude zero or one atom in any orientation of the same maximal-total tape. The normalized code has first/second dimensions d,e,t. The exact branch bounds and native generic non-quadric result yield t≤1; in the low-atom situation the dimension estimate e≥d+2 and the remaining native bounds leave t=0,d=3,e=5 or t=1,d=2,e=4. The quotient is by actual station words, not arbitrary coordinate strata; there is no lexicographic maximization or supplementary rank tie-break. The zero-free and rank-three evaluation conditions are necessary inputs to the ensuing exact source normalization.

In the regular t=1,d=2,e=4 branch the omitted set has size 4 through 8, not size one. For omitted size 4 the regular response has q=5 or 6. The q=6, Jordan q=5 (including moving gauge), and fixed semisimple q=5 terminals are locally Lean checked. Moving semisimple q=5 is an independently audited analytic branch, but its final assembly is not certified; size-5/6/7/8 and coupled or moving geometries still have outstanding unified terminals. The rank-one and singular response terminals are separately checked. The unresolved normalized local forcing interface must not be discharged by assuming the desired assertion that every orientation has at least two atoms.

In the moving zero-station conic analysis, the polynomial terminal in the separate Hinv chapter replaces the genus/Picard argument and requires the exact homogeneous kernel data, not merely a generic rank assertion. The restricted native rank transfer uses a full-coordinate completion, not a projected native rank shortcut.

## Finite physical graph partition

If the preceding forcing result is discharged, each orientation has at least two atoms. Each opposite atom can meet at most three stations and miss at most two independent physical axes, so the counts are at most five. Cyclic and reflection symmetries sort the counts. The twenty sorted triples are
222; 223,233,333; 224,234,244,334,344,444; 225,235,245,255,335,345,355,445,455,555.

Physical edges mean exact nonorthogonality of the reciprocal axes; triangles use one literal common support label. Count and matching filters on these necessary conditions have kernel-checked finite-to-physical coverage. All max-four and max-five profiles are excluded by the checked finite/physical interface. The low profiles transfer to the following literal **graph representatives**, not merely graph display aliases. The final sorted transfer theorem takes the remaining physical exclusions explicitly as premises.

| Profile | Representative graph triples |
|---|---|
| 222 | (1,1,1), (5,3,1), (6,5,3), (9,6,6), (11,6,6), (15,6,6), (7,6,6), (11,7,6), (6,6,6), (7,7,6), (14,11,1), (7,10,3), (10,11,3), (11,11,3), (15,11,1), (14,11,7), (15,10,3) |
| 223 | (7,30,27), (6,29,27), (14,14,22), (10,39,15), (8,47,31), (12,55,23), (6,30,27), (14,30,22) |
| 233 | (29,238,27) |
| 333 | (95,473,500), (238,238,238) |

There are 28 exact residual obligations. Nine have local physical Lean terminal checks: three high 222 representatives (14,11,1), (7,10,3), (10,11,3); five 223 representatives (7,30,27), (14,14,22), (10,39,15), (8,47,31), (12,55,23); and the unique 233 residual. Fourteen 222, three 223, and two 333 terminals remain to be integrated. The odd matching (6,6,6) has substantial checked chart/plane helpers but is not a whole terminal. The 333 symbolic rank/schur and affine subproofs are not yet whole physical exclusions. The (6,29,27) proof remains a local assembly task even though its mathematical candidate and many lemmas are checked.

## Corrections that must be retained

For the (7,30,27) representative (also displayed before permutation as (7,29,30)), a putative additional PU/PV plane label need not be wholly unassigned: respectively the old A0 solo label 5 or the old B0 solo label 7 may appear in its outside quartet. The relevant defining, missed and retained old station triples remain disjoint from that solo, which is exactly the scope needed for the size-five and size-six arguments. In the size-seven own-solo case, the rank-four outside quartet and nonzero full lift of its unique projected relation imply activity at the old mixed label. The companion actual C2 plane has the same seven labels. Its dual selectors at **both** 11 and 12 yield a contradiction: in PU the old label 4 must vanish, giving b=0 and 1−bz=0; in PV label 3 must vanish, giving a=0 and 1+a(1−z)=0. This does not replace one of the own solos by an unknown.

The full chart-zero normalization has an additional free parameter z0, which cannot be removed by the residual physical gauge. If a C2 solo V-column lies in ker b1, use it for the third physical direction. The resulting chart has b1=(1,0,0), V11=e2, V12=(−1,1,z0), U11 row (0,−z0,1), U12 row e1, with arbitrary z0. Otherwise the chart-one gauge has z≠1; z=1 is handled by swapping the two solos back into the full chart zero. The chart-zero size-seven PV case forces bz0=1 and c=0. The only possible extra rescue of the forbidden support four is the old solo 6, making the rank-one selector support [8,4,11,h,6], where h can be B0solo 7. Its held banks have ranks at least 4 and 5, so Sylvester's rank bound on five terms is at least 4, contradicting native rank 3. This is the general-chart correction, not the unjustified specialization z0=0. Both corrections are included in the locally checked 730 terminal.

## Intended conclusion, still conditional

With the remaining forcing and physical residual terminals proved and integrated, the maximal exact tape would fall into one of the exhaustive count profiles and hence into an excluded physical graph. That contradiction would give the desired ordinary rank lower bound over arbitrary fields by scalar extension. The proof map has undergone independent analytic reviews; it remains a **candidate** until the full Lean theorem, all dependency rebuilds, and full transitive axiom audit succeed.
