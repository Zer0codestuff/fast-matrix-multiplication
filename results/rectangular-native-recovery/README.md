# Recovering rectangular trace products at the sharp corruption radius

The oracle supplies one ordinary scalar trace of a cycle of rectangular matrix inputs. It hides the cyclic order, every physical width, and the linear charts of the inputs. Two marked labels are supplied and are at least three edges apart along both arcs. The error is one tensor with marginal rank strictly below half the raw dimension at **each** mark.

* [Sharp identifiability](HIDDEN-RECTANGULAR-WIDTHS.md): common clean clamps, quartet cut ranks, native shape and sharp ambiguity examples.
* [Arithmetic decoder in known order](RECTANGULAR-FULL-RADIUS-ARITHMETIC.md): a stacked square reference, rank completion, and whole action maps. Root extraction uses univariate factoring, local Hensel lifting and inverse Frobenius, including repeated roots in characteristic two.
* [Recovering hidden order](RECTANGULAR-UNKNOWN-ORDER-ARITHMETIC.md): the verified local product test discriminates actual edges; it first learns the two neighbors of each mark to remove the only possible spurious chord.
* [Native finite-field query threshold](FIELD-SIZE-THRESHOLD.md): for \(S=\sum_i q^{-w_i}\), polynomial times \(\exp(O(S))\) native scalar queries and computation, using a supplied \(S\) bound. A clean known-order lower bound reaches the same polynomial-query threshold. All final charts and junctions are native; internal finite-extension operations never require an extension-field oracle.

The five pinned fixtures check exact algebraic steps and adversarial controls. They do not implement or benchmark the entire decoder. These are recovery and oracle query results for ordinary matrix products, not new scalar multiplication counts. Neither unknown mark labels nor a general trace-isomorphism algorithm is asserted here.

Replay with Python 3, NumPy and SymPy:

    shasum -a 256 -c VERIFIED-SHA256.txt
    sh replay_all.sh

Set PYTHON to an alternate interpreter if needed.
