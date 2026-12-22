# Native approximation order of square-zero tensor lifts

Two results on the questions raised in [David Ganz, *Minimal border rank of concise tensors is NP-hard in every characteristic*, Question 11.5](https://hexagonmath.org/pdf/2612.04058v1):

- **Binary order two.** For every fixed h ≥ 2, deciding whether an n × n × n tensor has a width-n approximation over F₂ with first nonzero coefficient at order at most h is NP-complete. This holds for concise tensors with an identity slice and all other slices in a square-zero corner. In the reduction the yes-instances have minimum native order two, and the no-instances have geometric border rank greater than n. See [the reduction](binary-hardness.md).
- **Order one.** Over any field, a square-zero lift with n−1 independent nilpotent slice matrices admits a width-n first-order approximation exactly when those slices span an exact rank-one circuit and their actual row and column supports have dimensions summing to n. See [the criterion](first-order.md), including positive and negative examples.

The order is the power of the first nonzero coefficient, not the degree of the error. The binary decision problem at order one is not resolved here. These are tensor-approximation results, not bounds on the rank or exponent of ordinary square matrix multiplication.

Ganz's rank-one circuit construction and geometric collision obstruction are used as stated in the reduction. His theorem covers fixed h ≥ 2 over finite fields other than F₂. The binary extension here uses four tags of one Boolean witness rather than one full-support witness.

Run `bash replay.sh` with Python 3 to reproduce the exact finite checks supporting both proofs.
