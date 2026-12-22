# Reusable addition/subtraction schedule for the existing integral 8×8/336 formula

This is an exact evaluation schedule for the existing local D1047 integral formula, not a new low-rank decomposition. The independently checked executable preserves all 336 D1047 rank-one terms, up to moving signs between the factors of each term. It uses no division, no fixed-constant multiplication, and no free unary negation. Scalar products are in input A then input B order.

| Schedule | Scalar products | Add/sub |
|---|---:|---:|
| D1041, flat signed-pair CSE | 336 | 6,763 |
| D1041, reconstructed 48-leaf block schedule | 336 | 4,351 |
| D1047, flat signed-pair CSE | 336 | 4,409 |
| D1047, reconstructed 48-leaf block schedule | 336 | 3,265 |
| D1047, addition-only input-coordinate shears | 336 | 2,920 |
| **D1047, final executable with output-wire reorientation** | **336** | **2,868** |
| Published Cenk–Hasan §4, exact comparison | 343 | 1,314 |

Final addition breakdown: 807 to prepare A, 823 to prepare B, 1,238 to recombine. The output-wire rewrite eliminates all 52 previously explicit unary negations by changing the physical orientation of some intermediate wires and carrying the signs in subtraction order. Every gate in the executable is an actual binary plus or minus and both operand IDs are already available at that gate.

The formula's 7-product saving costs 1,554 extra additions/subtractions relative to published Cenk–Hasan. In a simple cost model with equal cost for each add/sub and a multiplication cost of lambda add/sub units, these particular schedules tie at lambda = 1554/7 = 222; the 336-product schedule is cheaper only above 222. This is not a hardware timing claim, a lower bound on possible schedules, or a gain in total operations at equal weights.

## Use and verify

~~~sh
python3 replay_compact.py
~~~

This independent checker expands each of the three exact linear stages, confirms every one of the 336 rank terms against the read-only local D1047 source (including redistributed signs), then checks all 262,144 ordered Brent coefficients over integers, and 12 dense fixtures over the noncommutative ring of 2×2 integer matrices. It also recomputes the Cenk–Hasan comparison from the separately verified ordinary-mm8 replay. Neither NumPy nor an optimizer is needed for use or verification. The local validated shadow can be reused directly:

~~~python
import json
from pathlib import Path
from replay_compact import evaluate

program = json.loads(Path("executable-1047.json").read_text())
C_flat = evaluate(A_flat, B_flat, program)  # row-major lists, length 64
~~~

For another ring pass zero, add, sub, and mul. The interpreter operates on the original integer addition/subtraction circuit and retains multiplication order. File executable-1047.json: SHA-256 38d4e9545331e0727d1a2e88930656c405e6c2392239798e5d2ba278ed07b69a. Replay receipt independent-replay.json: SHA-256 73796613718700bd76335d8e06fce06427fee0c9cb84360abab81c9cde42c820. D1047 source bytes: SHA-256 9d885e9297938ebd085839a833f78a6b38bd0c1ec0976edb9d8e0a213ce6be70.

## How the evaluation schedules were improved

1. The flat CSE baseline interns signed/proportional pair expressions, then realizes every integer coefficient by addition chains. It evaluates direct and transposed linear-map alternatives. The pair engine, copied unchanged as shared_pairs.cpp from local branch B's CSE, only proposes coefficient identities; all emitted schedules are checked with exact Python integers.
2. Instead of expanding 336 products into independent long forms, reconstruct the existing D1041/D1047 48-slot integral outer maps exactly, decode each slot's seven forms by choosing an integral four-coordinate basis, and transpose for output scattering. The product-level factors are rederived from the existing integer block tapes and verified against the pinned source. No alternative rank decomposition is searched.
3. Before shared pair elimination, select at most 44 integer input-coordinate shears per linear map (x_i replaced by x_i + k*x_j), use the exact inverse change on the coefficients, then allow reselection of each slot's short coordinate basis. The shears are compiled to actual additions. This improves the support presentation without changing any target linear form.
4. Compare alternative local physical-support groupings and shared adaptive basis banks; neither beat the selected shear-supported circuit. Final signed-wire orientation turns each realized gate into one actual plus or minus without requiring final sign negations. The reusable interpreter and independent exact verifier contain no search path.

To reproduce the main saved optimization sequence in this directory (C++20 and Python with NumPy needed only for generating tapes):
~~~sh
clang++ -O3 -std=c++20 shared_pairs.cpp -o shared_pairs.run
python3 flat_baseline.py 1047 1041
python3 hierarchical.py 1047 1041
OPENBLAS_NUM_THREADS=1 python3 shear_input_basis.py 1047
python3 freeze_final.py 1047
python3 replay_compact.py
~~~
The optional comparison scouts are cluster.py and shared_basis_dictionary.py. They write only local branch-E artifacts. The published baseline is Cenk and Hasan, [On the arithmetic complexity of Strassen-like matrix multiplications](https://doi.org/10.1016/j.jsc.2016.07.004), §4 equations (12),(13),(15), verified in ../ordinary-mm8/.
