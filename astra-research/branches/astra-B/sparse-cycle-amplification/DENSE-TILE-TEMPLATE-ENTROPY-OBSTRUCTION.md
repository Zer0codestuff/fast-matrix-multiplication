# Why fixed gauged templates cannot simply extend to arbitrary lift masks

Local scope check for the deterministic/random gauged-tile selected-entry results. This is an information-counting obstruction to one **representation**, not to general arithmetic circuits, rank, output-linear algorithms, or arbitrary selector schemes.

Fix equal macro groups of BD physical vertices per side, and F prescribed live macro pairs. In each choose an independent uniform D-lift of K_{B,B}, in the same fixed quotient coordinates; E=F B²D. Even allowing gauge choices and deletions after seeing the whole instance, with probability 1−exp(−Ω(E log D)) there is no expression using a library of P≤c F local templates for a sufficiently small fixed c, such that every physical local tile is a subgraph of some one relabeled template with at most C B²D edges. C≥1 fixed. The library itself may be chosen after observing the entire instance. Take B,D→∞, B log D≫log(BD), and log F=o(B²D log D), e.g. polynomial-size macro families. The statement says one must use Ω(F) distinct templates, not that any such template realization is impossible or expensive after full compilation.

## Count the whole adaptive library, not just its choice indices

In fixed quotient coordinates each target tile is a simple graph uniquely specified by B² independent permutations; different tuples specify different graphs. There are exactly (D!)^(F B²) equiprobable targets. Using log D!≥D log D−D, this has logarithm (1−o(1))E log D. Relabeling freedom in a purported representation does not erase any target entropy: a representation names a specific labeled graph, so counting all representations upper-bounds their union even if some name the same graph.

On BD×BD coordinates there are `(BD)^2` possible edges. A local template with at most C B²D edges has at most

    sum_{j≤C B²D} binom((BD)²,j) ≤ exp(O_C(B²D log D))

encodings for D large (use the largest term and `(e n/k)^k`). A full ordered library of P templates therefore contributes exp(O_C(P B²D log D)); this already covers choosing it adaptively. For each of the F local targets the description gives one of P indices, two arbitrary permutations of BD elements, and a subset of the chosen template's edges. Its combined cost is at most

    log P + 2 log((BD)!) + C B²D log 2

nats per tile. The fixed gauge term is o(B²D log D) in the stated regime, and the deletion term is also o(B²D log D). If log P could itself be huge because F is huge, the opening statement explicitly imposes `log F=o(B²D log D)`, ensuring `log P=o(B²D log D)`; any F polynomial in B,D and many larger scales satisfy it. More generally without that extra condition the exact exclusion applies whenever

    P · O_C(B²D log D) + F log P + o(E log D) < (1−δ) E log D

for fixed δ>0. For the polynomial F regime choose c small fixed so the library consumes at most half the entropy for large B,D. Dividing by the total # targets then gives the claimed exp(−Ω(E log D)) success bound. For arbitrarily large F where log P is not negligible, do not claim a linear number of distinct templates by this argument: the entire finite catalog can in principle occur many times and then be reused.

## What this rules out, including the tempting argument

The wide aggregate-moment masks use independent relabelings **of the same local graph**, not independent per-edge D-permutations per macro pair. The resulting rectangle discrepancy is strong despite vastly lower geometric freedom. Conversely sampling all physical lifted permutations independently has too much local structural entropy to be captured by a small number of comparable-size fixed matrix templates, even if they are chosen adaptively, even if fake edges are admitted and subsequently dropped, and even when only existence rather than a fast compiler is demanded. The physical mask itself must be reproduced because a fictional crossing may be used over all tag versions, but this does not authorize replacing a missing desired output by some other output.

Capacity distinctions: arbitrary linear coefficient matrices of an algorithm need not encode graph templates at all; unknown circuits might compute all these masks in optimal work. One could use templates of much greater density, splitting one local target among many templates, or tensor preprocessing that does not admit a graph-on-coordinates model. The entropy count does not exclude any such route; its purpose is to kill the false extension that simply batches arbitrary per-macro D-lifts using a few copy-selected coefficient stacks. All previous matched primary comparisons and restrictions continue to apply.
