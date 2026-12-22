# Ordered three-output product identity

Letters in this appendix are data, over any associative unital ring:
row leaf (a,b), row center (c,d), column anchor (u,v), column remote
(w,x). They are unrelated to the fields used for labels.

Use the three private products

    P0=(−a+b+c)(v+w−x)
    P1=(−a+c)(−u−v−w+x)
    P2=(a−b−c−d)(v−x)

and the two central products P3=cu, P4=dv and the two terminal
products H0=b(w−x), H1=(a−b)w.

Direct expansion preserving the order of factors:

    P0+P1 = au−cu+bv+bw−bx,
    P0+P2 = cw+dx−dv−aw+bw.

Consequently
    au+bv = P0+P1+P3−H0,
    cu+dv = P3+P4,
    cw+dx = P0+P2+P4+H1.

The central products' input coordinates are precisely (center line,
anchor point); the terminal products' coordinates are precisely
(leaf line, remote point). This coincidence is literal, without
rescaling or swapping components, under the parent note's routing.
This is the full product proof, sufficient independently of any
BCLR approximate tape; all 48 ordered coefficient entries are
checked over the integers and the complete schedule is also tested
on M_2(Z). No ring division, commutativity of multiplication,
subring restriction, or characteristic assumption is used in
the data identities.
