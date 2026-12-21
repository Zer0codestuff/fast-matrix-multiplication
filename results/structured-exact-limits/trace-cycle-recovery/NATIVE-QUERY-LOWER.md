# Exponential native-query lower bound for clean trace cycles

Let \(q\) and \(n\ge2\) be fixed. The unknown tensor over \(\mathbf F_q\) is
\[
F(x_1,\ldots,x_\ell)=\operatorname{tr}(M_1(x_1)\cdots M_\ell(x_\ell)),
\]
with each \(M_i\) an invertible linear map \(\mathbf F_q^{n^2}\to\operatorname{Mat}_n(\mathbf F_q)\). There is no corruption. A query specifies one vector at each site and obtains the scalar trace. Recovering the tensor exactly with probability at least \(2/3\), on every such input, requires \(\Omega((1-\kappa)^{-\ell}/(q^n-1))\) queries, where
\[
\kappa=\frac{q^{n^2-n}-1}{q^{n^2}-1}>0.
\]
Thus native-only product queries are exponentially weaker in cycle length at a fixed field and fixed side dimension. The bound also applies if the oracle reveals the full product instead of its trace, when the target is to recover the trace tensor.

Draw all local charts independently and uniformly from \(\mathrm{GL}_{n^2}(\mathbf F_q)\). If one raw query vector is zero the answer is always zero. Otherwise the physical matrices in that query are independent and uniform among *nonzero* \(n\times n\) matrices. For a fixed nonzero vector \(v\), a random such matrix kills \(v\) with probability \(\kappa\), because the matrices annihilating \(v\) form a dimension-\(n^2-n\) linear space. Conditional on survival in the previous factors, the next still kills the current nonzero vector with probability \(\kappa\). The product is nonzero only if at least one of the \(q^n-1\) starting vectors survives. Thus for any fixed tuple, the probability of a nonzero trace is bounded by
\[
p_\ell=(q^n-1)(1-\kappa)^\ell.
\]
The same bound holds for the full product's being nonzero.

Fix the coins of an arbitrary adaptive algorithm. Until it hits a nonzero answer, its sequence of probes is the deterministic all-zero transcript. A union bound over the first \(Q\) queries on that sequence bounds the probability of a hit by \(Qp_\ell\). On the no-hit path, its exact output is a fixed guess. The random tensor is uniform on the orbit of the clean cycle under independent chart changes, because it is the image of the uniform distribution on the acting group. That orbit contains at least \(|\mathrm{GL}_{n^2}(\mathbf F_q)|\) different tensors by varying only one site's chart: each chart difference is detected by setting all other physical matrices but one to \(I\) and varying the remaining matrix in the nondegenerate trace pairing. So the unconditional probability of a correct guess with no hit is at most \(1/|\mathrm{GL}_{n^2}|\). Averaging over the coins preserves these bounds. At least \((2/3-1/|\mathrm{GL}_{n^2}|)/p_\ell\) queries are necessary for the stated guarantee. If a query may be a sum of at most \(D\) pure queries, the same proof replaces \(p_\ell\) by \(Dp_\ell\).

Dense input, extension-field product queries, and general arithmetic-circuit identities are not covered. The proof is a native scalar-oracle bound, not a lower bound for ordinary matrix multiplication, cryptographic assumptions, or polynomial arithmetic circuits.

## Counting lower bound in every finite field

There is also an \(\Omega(\ell n^4)\) query lower bound for fixed success probability in any finite \(\mathbf F_q\). Fix one site's entire chart to the identity. At each other site independently choose any invertible linear chart fixing the raw vector \(I\). These choices produce distinct trace tensors: to identify one chosen chart from the full tensor, set all other variable sites to \(I\) and use the known site to pair each output against an arbitrary matrix. If \(d=n^2\), the number of choices is
\[
   M=\left(\frac{|\mathrm{GL}_d(\mathbf F_q)|}{q^d-1}\right)^{\ell-1}.
\]
A deterministic \(Q\)-query adaptive algorithm has at most \(q^Q\) answer transcripts, and hence correctly identifies at most \(q^Q\) of these \(M\) possibilities. The bound also applies to average randomized success, by fixing the coins over a uniform input. Success at least \(2/3\) requires \(Q\ge\log_q(2M/3)=\Omega(\ell d^2)\). The logarithm of the group stabilizer of \(I\) is \(d^2-d-O(1)\).

This matches the dependence on \(\ell\) of the [adaptive upper bound](ADAPTIVE-SUPPORT-DECODER.md) whenever the \(n^6\) startup cost is dominated by \(\ell n^4\), and the field meets that algorithm's large-field hypotheses. The exponential bound above is stronger when \(q,n\) remain fixed as \(\ell\) grows.
