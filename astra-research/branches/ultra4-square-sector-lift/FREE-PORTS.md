# Reconstruction after discarding all fifteen invisible gates

This is a distinct 335/Q target: keep the exact 321-term old corner but discard all fifteen original invisible gates and try fourteen wholly new terms. Unlike a three-deletion test, it changes the surviving ports' nonzero outer truncations freely. None of the attempted palettes gave a square formula.

## Fast exact-form field compiler

With visible old-corner dyads fixed, each projected cross dyad in their span can be represented by an explicit preimage vector. Choose its appended factor arbitrarily, and offset the visible appended coordinates using that preimage. After doing this on both arms, the restored middle slice tensor consists of a native-kernel block plus cross terms linear in each preimage and a mixed term `sum_s wA_s wC_s B_s`. An A-only group's appended row is shared over its participating gates; a C-only group is symmetric. This algebra also handles two individually out-of-span cross dyads with common appended factor, provided only their sum lies in the span. The modular screen asks for sufficient middle slice rank before trying to solve for actual restored factors. It is not a rank lower-bound proof over Q by itself.

The exact fine sparse-probe catalogue produces 22 and 24 genuinely new embedded cross dyads, respectively, including candidates whose unique represented support in the probed independent basis has many labels. A separate exact global fibre probe found seven and six other nonliteral visible-cross rays. All seven/six are inactive on the chosen four-dimensional shadow. Their rational membership is checked with exact dyad equality, not merely modular membership.

- Coordinated FP/PF/PP changes in two or three different coarse sectors: 160 per source, best middle annihilator dimension nine on the tested seam.
- With cross additions from the new rational palette: all 455 native invisible triple deletes on 19 selected cores per source, 17,290 chart/deletion attempts; no necessary-condition hit after at most two new cross ports.
- Invisible middle motion inside existing cross fibres: 504 sampled palettes; no necessary-condition hit.
- Rebuild all ports from scratch: 1,115 and 1,181 distinct tested palettes on the native cores, and 931 and 918 on two recoded corners. Best remaining middle dimensions after the allowed doubly invisible additions were respectively 1, 1, 8 and 8. No exact lift is implied by these misses.
- Two visible active clone splits: solve both cross quotient equations for a sampled relative ratio, then test the resulting full shadow. The 701 retained nontrivial samples had best remaining middle dimension three.
- Dependent two-gate cross pairs, both gates sharing one appended form: 336 cases per source. Reconstruct each pair from a rank-two sum of three visible cross dyads. Best residual middle dimension after the permitted additions was five. These candidate supports are finite and do not exhaust the rank-two intersection.

## Exact active-cross geometry in the native fixed visible span

For a middle contraction subspace X, any rank-one cross dyad b⊗c in the native visible span, with b nonzero on X, must have c in the span of the visible outer factors whose middle rays act on X. Intersect the native cross span with this smaller outer support using an exact kernel after quotient by that support. This decides the geometric question rather than relying on sparse probes.

For the h-only projector, the exact intersection contains just seven native cross dyads in each arm, and their 21 wedge columns are independent. Thus every cross dyad acting on the missing h direction is a native clone. Any alternative of independent appended ports whose cross dyads each lie in the native span must supply at least one effective doubly invisible correction on that direction: a native-cross clone can be absorbed into the corresponding original appended coefficient, leaving only a doubly invisible product with its original B ray.

For the hard-pair 4D projector, the exact intersection is the 25 active visible dyads, not all 321. There are 299 independent nonzero wedge columns; the sole omitted pair shares an outer ray, and gives exactly the only nonliteral shared-factor pencil in either respective arm. The two middle factors of that pencil lie on the critical center, and their projected middle span is two. A complete orbit replay is in the `active-cross-locus-v2-*-32.log` and corresponding JSON files. These are geometric statements that apply to individual cross dyads in the original visible span; dependent repair batches may use genuine rank-two secants with neither factor dyad in that span.

A useful next direct target is to find rank-two cross dyads not obtained from simple same-fine triples, and jointly use a dependent batch in **both** arms. Alternatively, start from the two exact smaller rectangular cores and introduce visible changes on genuinely different fine labels, rather than revisiting the now-closed four-dyad center. No square count changed and nothing was published.
