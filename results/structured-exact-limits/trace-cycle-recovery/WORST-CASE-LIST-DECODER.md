# Worst-case polynomial list decoding to the full radius \(r<n\)

Given a tensor \(S\) of format \(n^2\times n^2\times n^2\), find **all native** ordinary square matrix multiplication completions that differ from \(S\) by a tensor with marginal ranks at most \(r<n\) in **some two** modes. Over the fields and arithmetic models specified in [the two-chart proof](TWO-MARGINAL-DECODER.md), this takes randomized polynomial time and returns at most
\[
  12\,\left\lfloor \frac{n}{n-r}\right\rfloor^3
\]
distinct tensors. Over the stated finite fields this is exactly the native list. Over Q, the routine covers every native completion, but extra rational outputs with only extension-field orbit witnesses are labelled geometric, not certified native. Here \(n\ge3\). List decoding is necessary past the worst-case half-radius. In particular there is no promise that an arbitrary reported input has a clean completion. Returned candidates have exact verification of their low residual marginals and the explicit ordinary formula over their declared coefficient field. The uniqueness conditions in [the three-chart certificate](THREE-CHART-CERTIFICATE.md) make a nonempty list a singleton, including generically all the way to \(r=n-1\). This result does **not** rely on generic rank saturation of any off-diagonal block.

## Enumerate the two matrix charts

Try each of the three marked pairs, called B,C for the proof. Any valid clean tensor has a determinant polynomial \(f_B\) dividing the observed B-slice determinant to multiplicity at least \(n-r\), and similarly for C. These observed determinants are nonzero if the corresponding modes are a valid marked pair: the error-kernel codimension is \(<n\), so a physical invertible slice exists there. A zero determinant therefore rejects that pair. Let \(t=\lfloor n/(n-r)\rfloor\). Since the total degree is \(n^2\), each nonzero determinant has at most \(t\) irreducible degree-\(n\) factors of the required multiplicity. Factor and try each pair. A genuine factor has a matrix chart supplied by determinant equivalence, up to left/right sandwiches and transpose. Over \(\mathbf Q\) the routine may use its promised extraction over an extension: run it within its polynomial bound and ignore failed chart extraction or invalid output, and only accept ultimately verified rational tensors. On every genuine factor the extraction has the promised success probability. Then try the four transpose choices and use the exact clean-ruling junction test. In the actual orientation of any valid solution this determines its shared B–C junction up to scalar, since \(r<n\) and its two marked error supports have dimension at most r. Absorb that scalar into the remaining A chart.

## Enumerate the last factor with a symbolic compressed spectrum

In aligned coordinates the observed A-slice pencil is
\[
  Z(X)=I_n\otimes M(X)+F(X),
\]
where \(X\) is the A argument in arbitrary observed linear coordinates, \(M\) is a hidden linear isomorphism to \(M_n\) (using a fixed transpose convention), and the matrix error pencil has rank at most \(r\) over the fraction field in X. Introduce independent symbolic \(u,v\) of length n and \(z\). The observed \(n\times n\) pencil and its characteristic polynomial are
\[
  D(X,u,v)=(I_n\otimes u^{\mathsf T})Z(X)(I_n\otimes v),\qquad
  P(z,X,u,v)=\det(zI_n-D(X,u,v)).
\]
For any valid solution in the chosen charts, \(D=hI_n+G\), where \(h=u^{\mathsf T}M(X)v\) and \(\operatorname{rank}G\le r\). Over the fraction field in \(X,u,v\), the eigenvalue h then has geometric multiplicity at least \(n-r\), hence algebraic multiplicity at least \(n-r\). The factor \(z-h\) is monic in z, irreducible in the multivariate polynomial ring, and divides P there to the required multiplicity by monic division. Since P is monic of degree n in z, the number of such factors is at most t, even counting factors after extension. Its total degree is at most \(3n\); its determinant has a polynomial-size arithmetic circuit. The usual randomized exact circuit factoring therefore extracts all candidates in polynomial time.

For each eligible monic factor of degree one in z, evaluate minus its value at z=0 on the coordinate vectors in the three variable sets. These \(n^4\) exact evaluations give the candidate linear chart \(M\). No polynomial identity test for multilinearity of an arbitrary spurious factor is required: the candidate is valid only if \(M\) is invertible and the reconstructed genuine multiplication tensor and its two residual marginal ranks pass exact verification. This verification also ensures that errors in unsuccessful extraction on nongenuine determinant factors do not produce false positives. A genuine factor always gives the original M exactly. Invert all chosen coordinate maps and deduplicate tensors across branches. The branch count is \(3t^2\cdot4\cdot t=12t^3\).

This is a completeness proof: every feasible tensor appears in the list once the finitely many calls to factoring and determinant equivalence on genuine factors succeed, amplified to high probability. No claim is made that an arbitrary branch with small residual necessitates choosing the originally intended tensor. Returning the set rather than a single arbitrary completion is what avoids overclaiming outside the sharp unique radius.

## A sharp per-chart list fixture

Choose distinct scalars \(\alpha_1,\ldots,\alpha_n\) and set the n observed diagonal blocks to \(M_i(X)=X+\alpha_i X_{22}E_{11}\). All \(M_i\) are invertible linear charts. At \(r=n-1\) each repeated-block candidate \(I_n\otimes M_i\) is valid: its errors on the other \(n-1\) blocks have independent one-dimensional supports in each of B,C. The compressed characteristic polynomial has precisely n factors \(z-u^{\mathsf T}M_i(X)v\), so all n are needed. The collective B/C error supports in this example project onto rank at most one in a single multiplicity block, explaining why a generic full-rank off-diagonal test cannot serve as a worst-case decoder. This gives genuine multiplication completions in aligned charts, not just matrices unrelated to the multiplication tensor.

The exact replay also includes a spurious linear eigenvalue factor whose reconstructed tensor fails the marginal checks. It is rejected rather than being mistaken for a second completion.

