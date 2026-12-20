# The partial-octad follow-up

The complete six-ray sign-octad census finds 9,408 projective maps:
192 match all eight rays; 9,216 match exactly six; none matches
exactly seven. For each of the 28 choices of six source rays, take
an independent four-ray basis. The coordinate supports of the two
other rays connect the four basis columns, so the image choices
determine all relative scales. Exhaust every target basis image
and the two remaining mapped rays, and check all eight rays
exactly. `partial_octad.py` reproduces the calculation.

At ≥37 shared terms between the three core stocks, ≥21 of the
matches are physically rank-one. This implies at least six image
rays and six row rays match, since losing three such rays loses
twelve distinct rank-one terms. Both sides cannot match only six:
the two omitted image rays lose eight incident terms, the two
omitted row rays lose eight, and at most four are counted twice,
leaving at most 20. Thus one direction uses a full projectivity.
The partial/full pair census composes the exact projective octad
maps through the physical frames; its arithmetic on rank-two
factors is modulo 65,521 and conservative for exact matching.
All 27 source/target/mode decisions leave only the previously
exactly verified 1,152 full 48-term identifications. There are
zero additional partial identifications of size 37 through 47.

Replay: run `partial_octad.py`, then `partial_port_emit.py` to
make the input. Compile `partial_port37.cpp` with C++20 and run
the scanner on that input. This still does not rule out genuinely
lower-overlap ports, which are one remaining direct avenue.

The optional eleven-slot growth scout found 3,552 bounded
extensions of the hard ten-slot cores. Its follow-up commutator
pass was not completed; no conclusion is claimed for them.
