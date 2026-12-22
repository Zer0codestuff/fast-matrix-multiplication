# F648 · Fixed-level flip undecidability with irreducible endpoints

**Theorem conditional only on the already audited D731/D732 machine reduction.** There exist fixed integers N,r and a fixed rational **irreducible** scheme H for ordinary N-square multiplication such that, given another rational irreducible length-r scheme, testing connectivity to H within that level of the Kauers–Moosbauer physical quotient flip graph is c.e.-complete. Irreducible means their literal Definition 2, not just absence of pairs sharing two factors. Intermediate schemes are *not* required irreducible. This does not decide whether a first reduction is reachable; our arming states can deliberately be disarmed. N,r and the target are still fixed, with only rational source data varying. This result has no new product-count upper bound.

## 1. Four paid atoms per opposite pair

Let S be the old arithmetic core at the unpadded reference rank R+τ. Fix p from D731's original bounded macro requirement, before choosing the clean-giant replication size. For each of the p reserve identifiers allocate new independent coordinates in each leg, private to that identifier and outside the old core. Denote the two new A coordinates a,u, the three new B coordinates b,x,y, and the four new C coordinates c,v,w,t. Introduce the four displayed gadget terms
```
P = (u,b,v),   Q = (a,x,c),   Rg = (a,y,w),   U = (a,b+x,t).
```
Here (a,b,c) denotes the actual rank-one atom, not an ordered vertex label. Each new C axis is a distinct additional star direction. Their AB dyads are independent on this private A×B rectangle: the u dyad is separate and x,y,b+x are independent on the a-row. Supports are disjoint across gadgets and old core. Use the resulting enlarged core as the input to the D731 universal arm construction; use a factor basis respecting the direct private rectangles, including a,u and b,x,y. Its distinct complement coordinates are a0,b0, its central universal arm is Z=(a0,b0,c0), and its basis carriers are P_i=(a_i,b0,α_i), Q_j=(a0,b_j,β_j). All α_i,β_j,c0 are further private C-star coordinates.

The old C-star slices, these 4p gadget slices, and the universal arm slices are independent. If the total count of new paid slices is m, every exact list for the enlarged core therefore has at least τ+m columns for a full C-star pivot basis. Kill all such columns by a functional taking e0 to 1, then restrict A and B to the original arithmetic-core coordinates, deleting all gadget and universal-arm A/B directions. This gives the old I_R anchor, requiring R further nonzero slots. The standard list plus the paid carriers attains R+τ+m; only the 2p zero-pair atoms count as slack. In the D721 comparisons retain the full enlarged fixed C space and all formal slots through that final A/B restriction exactly as in D731 §1. It is the same proof with a larger paid C-pivot rectangle; after deletion none of the new slices affects old readback, and deletion cannot increase change in W rank. The negative induction, including bounded exterior tracking and the order in which p then the replication parameter are selected, is unchanged. The gadget terms are fixed at the ordinary macro boundaries and do not enlarge the q0 packet of edited arithmetic terms.

## 2. Arm each pair independently, including the last

At an ordinary canonical machine endpoint, all opposite pairs are on the Z ray with distinct magnitudes, and the positive machine runs the original D731 simulation using them in that state. To hide them, process each independently. For a chosen gadget route the corresponding pair to ±(a,b,c) by the elementary two-flip carrier move D731 §2. **No helper pair is needed:** the following coordinate shifts use only fixed paid carriers, restored exactly at each shift.
```
A: a0 → a0+a → a               shared B=b0; donors P_a then Z.
C: c0 → c0+c → c               shared A=a with Q, then shared B=b0 with Z.
B: b0 → b0+b+x → b0+b → b     shared A=a; donors U, Q, then P_a.
```
All endpoints in this schedule are nonzero and no shift ends at the negative of its preceding coordinate. Generic temporary shared pair amplitudes avoid the finite literal obstructions of D731 §2. Set the destination pair magnitude to 1 at the end; ±(a,b,c) is distinct from all other atoms, even from the four paid gadget terms. Reserving an additional free pair for the last transport is unnecessary.

Apply exactly three Definition 4 flips, all unit-parameter after choosing the signs in the factors:

1. On the positive pair member and P, common B=b, shift the positive A to a+u, changing P to (u,b,v−c).
2. On that positive member and Q, common C=c, shift positive B to b+x, changing Q to (−u,x,c).
3. Write the negative member as (a,−b,c). On it and Rg, common A=a, shift its C to c+w, changing Rg to (a,y+b,w).

Thus the six final atoms on the gadget are
```
(a+u,b+x,c),   (−u,x,c),   (u,b,v−c),
(a,−b,c+w),    (a,y+b,w),  (a,b+x,t).
```
Their sum is P+Q+Rg+U. The two opposite reserve atoms have become ordinary distinct nonzero atoms and the count has not changed. All three intermediate replacements involve distinct nonzero atoms, by direct private coordinate comparison. All chosen arming sequences can be inverted exactly, since each step is an ordinary flip. The armed endpoint itself does not depend on the choices of temporary amplitudes. Both endpoint computations can therefore be rational and entirely independent of any random search or evolving outside tape.

## 3. Complete Definition 2 test, not just checking pairs

Group terms by the projective ray in each possible shared leg. Irreducibility is equivalent to linear independence of the *whole group* of vectors in both of its remaining legs. This is equivalent because Definition 2 permits every subset and every permutation of the legs.

For a single armed gadget, the repeated groups are precisely:
- A=a on the last three entries: B vectors −b,y+b,b+x and C vectors c+w,w,t are each independent.
- A=u on the second and third entries: x,b and c,v−c are independent.
- B=b on the third and fourth entries: u,a and v−c,c+w are independent.
- B=b+x on the first and sixth entries: a+u,a and c,t are independent.
- C=c on the first and second entries: a+u,−u and b+x,x are independent.
All other shared-ray groups are singletons. Different gadgets have private coordinates in **every** leg; no group mixes them or old arithmetic-core atoms. The latter are irreducible amongst themselves because they have exact minimum length for S (the Definition 2 reduction argument works for any tensor).

The universal arms alone have two nonsingleton groups: A=a0 collects all Q_j and Z (their B vectors are a full basis and their C decoders independent); B=b0 collects all P_i and Z similarly. A basis ray inside the pre-arm core can acquire at most one extra P_i: b0 is independent of all pre-arm B factors in its group, and α_i independent of all their C factors. The symmetric argument covers B and Q_j. The C of each universal arm is private and no longer appears in any reserve atom. Finally the tracked exterior (including D732's optional null sentinels) has pairwise different rays modulo the full enlarged core in every leg, by the order-K≥2 exterior independence; it supplies no new common-ray group. Thus both armed endpoints are truly irreducible.

## 4. Reduction and exact replay

Let H0(x),H0(*) be the ordinary hard endpoints of the enlarged D731/D732 construction with unarmed reserve, and H1(x),H1(*) their explicit armed transforms. Use the private arms throughout the augmentation before picking the exterior markers. There is a same-count elementary path from each H0 to its H1 for every input; no halting is needed for either path. Therefore [H1(x)] and [H1(*)] are connected exactly when [H0(x)] and [H0(*)] are connected, by concatenation and symmetry of the same-level edges. It suffices to fingerprint the *unarmed fixed target* H0(*) as in D732: the equivalence takes place in its graph, so no additional endpoint-lock calculation is needed. The input-domain promise of Definition 2 irreducibility is mechanically checkable by grouping factor rays and exact rational rank. The upper semidecision, fixed-target and fixed-side properties all transfer. A finite field is not covered.

Run python3 F648_verify_irreducible_endpoint_arming.py. Independent sparse exact rational replay includes p=1,2,5, 304 forward+inverse elementary edges, 112 coordinate-pair moves (56 in each direction), and 366 independent whole-group/remaining-leg rank tests. Every intermediate list has the same number of distinct nonzero atoms, its forward and inverse algebra is checked exactly, and the final sum equals the tape without its zero reserve. Fixture arithmetic core is a small diagonal proxy; the rank/slack transfer is by the proof above, not a computational inference. No publication.
