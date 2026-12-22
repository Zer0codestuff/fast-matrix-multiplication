# D727 · D725 fixed-level arbitrary-2→2 connectivity even between irreducible endpoints

Private corollary (not a change of scope of the currently approved D725 summary). The fixed-shape rational literal endpoint connectivity problem of D725 remains c.e.-complete when both the specified input and the fixed target are **irreducible in the usual shared-factor sense** of Kauers–Moosbauer Definition 2. Intermediates are unrestricted and can be reducible. Moves are still arbitrary exact 2→2, not ordinary elementary flips throughout; no first-reduction hardness follows. The reservoir can be hidden initially and at the terminal endpoint by a fixed small exact module.

## 1. Four-term irreducible module of known rank two

Take independent A,A' in the first factor, b,b' in the second, and independent c,c',c'' in the third. Set Y=A b' c', X=A'(b+b')c''. The list
    A b c,   −A b c,   Y,   X
has tensor Y+X. Flip the first atom and Y at shared A to replace them by A(b+b')c and A b'(c'−c). Then flip A(b+b')c and X at shared B=b+b'. The resulting exact four-term list is
    (A+A')(b+b')c,
    A b'(c'−c),
    −A b c,
    A'(b+b')(c''−c).
It is a finite set and ordinarily irreducible: the only repeated factor-ray groups are
- A ray shared by terms 2,3 (and the corresponding − sign absorbed in another factor);
- B ray b+b' shared by terms 1,4;
- C ray c shared by terms 1,3.
Each such group has independent other factor banks. Thus there is no reducible shared-factor group. Its tensor has rank 2 by simultaneous independence of the three factor banks of X,Y. Reverse the two ordinary elementary flips to expose the opposite pair ±A b c and leave X,Y fixed. Both directions use exactly two nonzero elements at a time and preserve count. This is purely a constant-size private module, not a way to turn an arbitrary initially irreducible list into a reservoir.

## 2. Use fixed disjoint modules instead of literal initial reserve pairs

For the fixed number P of D725 reservoir pairs, add P disjoint copies of this four-term module with all factor supports disjoint from the arithmetic core and from one another. Compensate their constant tensors together with the arithmetic core when embedding the ordinary square, so the exact ambient tensor is still T_N. The full augmented core has rank r_core+2P: while no general direct-sum rank additivity is assumed, the known X,Y terms in these P modules form a literal diagonal of 2P atoms independent modulo the arithmetic core in each mode. The C881 diagonal argument gives the claimed rank. The declared core spaces for exterior independence include all module directions, also the canceled c coordinates; rank additivity does not require the entire declared support to be concise. Select C projection for machine readback to discard all module decoder spaces.

The exact starting and target formulas both display the four-term **hidden** module states. The arithmetic core is in a minimum list at each specified endpoint, hence irreducible. The disjoint private supports guarantee no shared factor ray between modules or between a module and the core. The C881-coated ballast factor bank is independent modulo these full spaces, and pairwise internally, so it adds no reducibility. Thus both prescribed literal endpoints are irreducible in the standard sense.

Positive: unpack each module by its two inverse elementary flips, yielding one opposite pair per module, standardized as that module's own reservoir identifier. Keep its now-unexposed X,Y outside terms fixed. D725's arbitrary 2→2 simulation then uses the active reservoir; canonical identifiers need not share one ray (the relabeling step is allowed). At the final arithmetic target return every canonical opposite pair and repack its module by the two forward flips. Count never changes, and no identical atom is present (private supports and the same finite-set generic choices in D725). The macro arity q0 is still absolute and independent of P, and the extra module pack/unpack moves themselves are elementary.

Negative: start with length r_core+4P+B, slack 2P over the reference minimum r_core+2P+B for the collected augmented core plus exterior. Apply D721/C890 tracking to this augmented core; every projected list to the arithmetic S tensor has at most r_core+2P+3(2P)=r_core+8P formal terms, because C drops the module spaces (individual zero slots may be discarded, but need not be). Use D720 with effective slack 8P and actual k=2, choosing the robust copy count after P. Moving A/B projections preserve the **augmented** core and kill the missing ballast, differing neither in fixed C basis choices nor the resulting exact arithmetic S. All terminal/initial readbacks reduce to their intended canonical source configurations. Thus no new false-positive connection. The integer-start/positive-rational and arbitrary characteristic-zero extension statements remain as in D725; the module itself has ternary integer factors in its supplied coordinates.

Intermediates necessarily include the displayed opposite pairs along this constructive route, so the theorem does not impose irreducibility on all path states and does not detect whether an irreducible input can ever reach a first reduction. Nothing published.
