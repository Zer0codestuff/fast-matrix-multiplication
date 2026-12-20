# The m=13 common-kernel chart is reduced to p=21 and a one-off Gotzmann case

Private conditional progress, not an unconditional rank109. For hypothetical exact rational R108 of ⟨6,2,13⟩ the old Cartan comparison (unchanged skew budget) first gives l≤10 without assuming no common kernel, so p≤23. If a generic common kernel exists F500 gives a full weighted quadratic space Q of dimension21 in P. This note excludes p22,23 and the p21 **minimal** shadow subcase. Thus only p21,l8 with seven pivot quadrics of cubic shadow dimension23 remains in the common-kernel problem.

## Six-quadrics lemma at cubic shadow at most 20

Let E be any six-dimensional quadratic subspace on five variables, with dim(V E)≤20. It contains bV for a nonzero linear b. Here is a proof independent of semicontinuity of saturation.

A finite monomial check (F549 enumerates all choose(15,6)=5005 leading sets exactly) shows that the only leading shapes with shadow≤20 have shadow19 and contain a complete five-member star {X²,X x_i : i=1,…,4}. This can also be inspected from the two orbits (extra monomial y² or yz outside the star); the enumeration is part of the proof. E therefore has an echelon basis, after clearing all five X-coordinates,
    Q0=X²+f0, Qi=X x_i+f_i (i=1,..,4), and q,
where f_i,q are quadrics in W=span{x1,…,x4}. From X Q0, x_i Q0, and x_i Q_j (one per unordered pair) we get a 15-dimensional subspace of V E that projects isomorphically to the X-divisible cubics. Consequently U=(V E)∩Sym³ W has dimension at most five, and contains qW of dimension four. In S=k[W]/(q) the cubics x_i f_j−x_j f_i thus span at most a line. If that line is nonzero, write these classes as c_ij z. The Koszul triple identities give
    (c_jk x_i − c_ik x_j + c_ij x_k) z=0  mod q.
For any nonzero c_ij, the two distinct other indices k give independent linear forms. But a nonzero class z modulo a nonzero quadratic cannot be killed by two independent linear forms: by unique factorization q|z L1 and q|z L2 would imply q|z. Contradiction. Thus all skew cubics vanish modulo q.

Choose regular independent linear forms from W modulo the principal ideal (q) (a general pair is regular in this dimension), and use x_i f_j=x_j f_i first on the pair, then with the nonzero divisor first member. It follows f_i≡L x_i mod q for a single linear L. So b=X+L times every x_i belongs to E. Put g=f0+L²; then every x_i g = x_i Q0−(X−L)(b x_i) lies in U. If g and q were independent quadrics, gW and qW (dimension four each) would intersect in dimension at most one by unique factorization; total ≥7>5. Hence g is a scalar multiple of q, so bX belongs to E as well.

## Application and the last genuine gap

Work at a generic pivot and generic invertible multiplier T as in F547, replacing weighted Q by TQ if needed. Let E=(J_a∩Q_T)/aD inside the five-variable formal quadratic space. At p=22, generic intersection has dim12 (it cannot be 13 or P⊂Q_T), so E dim6. Its cubic shadow has dim≤19 by H≤29 and the restricted skew bound 40−(30−shadow). The lemma gives the requisite factor. At p=23 the generic intersection is 11 or12; in dimension11, E dim5 and the maximal-syzygy lemma F544 applies; in dimension12, E dim6 and H≤30 implies shadow≤20 as required. Thus F547 ramification excludes all p=22/23 common-kernel cases.

At p=21, E dim7 and H≤28 imply shadow≤23 (the minimal possible is22). If shadow=22 exactly, Macaulay–Gotzmann as in F545 gives h2=8, h3=13, polynomial binom(d+2,2)+d (Gotzmann number two); its saturated degree-one ideal is nonzero and its degree-two part agrees with E. Again bV⊂E and F547 excludes it. Shadow23 is genuinely different: F549 gives explicit monomial 7-spaces with shadow23 and no factor bV (sets of size seven with no full star), so the m11/m12 factor strategy alone cannot close it. At this last subcase H=28 and the restricted five-input square Koszul image already exhausts H. This is a concrete structural constraint beyond the failed factor property, not an announcement of a global rank109.
