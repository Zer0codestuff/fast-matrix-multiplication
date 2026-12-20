# Fixed-level flip-graph connectivity is PSPACE-complete over F2

Given two explicit square matrix-multiplication schemes over F2 with the same product count, deciding whether they are connected by exact two-product flips at that count is PSPACE-complete. The result holds in the standard quotient by multiplication symmetries, answering the fixed-level connectivity question in [Kauers and Moosbauer, Flip Graphs for Matrix Multiplication, §6](https://arxiv.org/abs/2212.01175).

Read [the reduction](TWO-FLIP-PSPACE.md), then [the symmetry-quotient argument](ORBIT-QUOTIENT.md). The exact fixtures check three ordinary 14-by-14 endpoints, the moves connecting them, and the rank profiles and moment identities used to isolate the symmetry guards. The fixtures illustrate the construction; the general claim follows from the proof.

This result is about the complexity of constant-count search. It does not improve the rank or exponent of ordinary matrix multiplication, or settle reachability when temporary count increases are permitted.

Run from this directory with Python 3 and its standard library:

```sh
set -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B two_flip_fixture.py | cmp - two-flip-replay.json
python3 -B orbit_fixture.py | cmp - orbit-replay.json
```
