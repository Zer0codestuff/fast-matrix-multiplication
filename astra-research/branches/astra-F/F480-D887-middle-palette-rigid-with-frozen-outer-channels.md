# Exact obstruction to extending the middle DPS48 palette using only its local channels

On the legal normalized six-variable D948 marked exterior torus, the known D887 exact ordinary 48 chart has a reciprocal middle pair, (x_1y_1=1). This equation is **necessary** for a completion which varies only the middle vertex of the literal base channel tape, even allowing arbitrary four-by-four matrices for each of the 64 middle core blocks instead of requiring them to factor. It is also necessary for any single middle channel replacement that works simultaneously with the full two fixed outer D887 channel families. The proof is over the rationals and its extensions.

At the literal base, a sufficient way to describe the restriction intrinsically is to keep the opposite physical leg fixed projectively in every slot and the outer column space of leg 0 and outer row space of leg 1 fixed slotwise (containment suffices). After absorbing opposite-leg scalars into an adjacent factor, split the fixed leg-2 matrix in each slot as (L_2R_0). Then choose fixed bases (L_0,R_2) for the stated column/row spaces, and write the two other legs as (L_0R_1) and (L_1R_2). The entire allowed change is in (L_1,R_1). The exterior factors are trace-normalized; middle local weights can be chosen to be their original nonzero weights because outer channels have been fixed. Canonical middle projectors are compared only up to simultaneous conjugation, which preserves the obstruction.

## Exact elimination, one matrix entry already suffices

Let the slot channel multiplicities be 1 on slots 0–31 and 2 on slots 32–47. Fully expanding the three (L_aR_{a+1}) products per slot gives 160 scalar index triples. Use one more channel for the target, with signs (+,+,-) at the three vertices. Hold all outer channel arrays fixed at base, and express the 256 contractions (outer coordinate pairs) for each fixed middle output coordinate as a linear system in 97 coordinates: 32 exterior entries, 64 core entries and the identity entry. One of the three internal channel indices is unused at the middle, so the two copies of that coordinate are added before elimination. Exact elimination gives rank 73, rank 63 on the core columns and ten independent exterior-and-identity relations. The same relations result from the 961 compressed pair products of the full two outer D887 coefficient spans.

For example, write (W_i=d_i P_{1,i}), with (d_i) the original middle trace of slot (i). One mandatory relation (zero-based indexing) is
$$
 2W_0+W_{16}+W_{17}+2W_{18}-2W_{19}-W_{29}+2W_{30}-W_{31}+4I_4=0.
$$
Substituting the literal D948 rational projectors, the (0,0) entry in their canonical basis is
[
 rac{4(x_1y_1-1)}{(x_1-1)(y_1-1)}.
$$
All 64 nonidentically zero entries of the ten relation matrices have numerators divisible by (x_1y_1-1). Therefore the stated chart direction cannot assign the middle pair independently. Arbitrary core block choices cannot evade this linear relation. It does **not** prevent a different 16-term core that co-moves outer channels even while the outer marked exteriors stay fixed.

## Failed symmetry shortcut

The complete-graph edge colors the tuple of pair traces at the three vertices at the native D1069 rational seed ((-1,-1,-1)) give an exact necessary invariant for any physical vertex permutation and simultaneous slot permutation. Exhaustive colored graph backtracking yields 32 candidates each for identity and reversal of vertices 0/2, none for the other four vertex permutations. All 64 surviving exterior candidates lift by exact conjugacies and match all 16 core atoms, including for reversal with the transpose appropriate to the cyclic orientation. Consequently the two outer vertices can be exchanged, but no marked physical symmetry of that seed transports their two-parameter channels to the middle. This is compatible with alternate seeds, nonphysical movements or alternative factorizations.

## Reproduction

Run `../../../.local/env/bin/python -B f472-replay/verify_F480_D887_fixed_outer_channels_obstruction.py` and repeat with `--base`. Pins: D887 658de66471f71b6b447a1388f005c9c3d684a8103679e9d7eb2b533843f7a1a3, D948 63a28cf23bed1f55bbffc782130f9f39b55c40c7b2fdf5ee52c3a303cccb1dd8. Results respectively 994676f68917db61d43948edce149a0263bb8f791cedb3f46f87f75b09fa6471 and 96b7c0b05047af77eea0f0ce7244b33ceb339d23f28acadf7927de906d4d0852. F479 symmetry replay `f472-replay/verify_F479_base_D1069_vertex_permutations.py`, output a9056d7598f26b38a378ca53eea925543a2dffe1cb54b83d5092ef7dad8684b3. The starting matrix multiplication tape is Dumas–Pernet–Sedoglavic, [arXiv:2603.18699](https://arxiv.org/abs/2603.18699); no general rank lower or priority claim.
