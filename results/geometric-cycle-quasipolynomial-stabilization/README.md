# Quasipolynomial geometric cycle-subrank stabilization

`PAPER.md` is a self-contained English mathematical account. It proves an all-field bound on the arity at which an ordinary width-q cyclic matrix-product tensor can no longer extract more than q independent scalar products, even geometrically. The sufficient arity grows as 2^{O(log²q)} rather than the previous factorial-order bound. It also supplies the corresponding ordinary exact result, a network corollary, and a characteristic-zero barrier to degree-(q+1) sample equations. It does not change the ordinary full matrix multiplication exponent or product count.

The included deterministic checkers use only Python 3's standard library. Run:

```
shasum -a 256 -c SHA256SUMS
bash replay.sh
```

They replay path filtration identities and labelled arrow matrices, lattice merge valuations and oriented interval quotients, a genuine Laurent triangle degeneration, and exact integer finite-arity comparisons. The general theorems rest on the proof, not sample extrapolation. No external coefficient catalog, proprietary dependency, or large generated arrays are needed.
