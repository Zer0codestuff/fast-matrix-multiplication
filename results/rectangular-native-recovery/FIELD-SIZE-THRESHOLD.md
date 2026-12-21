# Native product-query tractability threshold for rectangular trace-cycle recovery

Let \(F=\mathbf F_q\), let the cycle have \(\ell\ge6\) sites with raw dimensions \(d_i=w_{i-1}w_i\), all \(w_i\ge2\), and let \(D=\max d_i\). One oracle call uses a single base-field input at each site, producing a base-field scalar. Write the path penalty as
\[
                   S=\sum_i q^{-w_i}.
\]
With two **known** marked labels, far apart in the unknown order, and an adversarial error of simultaneous marginal ranks \(r_i<d_i/2\) at these two labels, the whole clean tensor, order and widths can be recovered with randomized exact computation and native product queries in
\[
          \operatorname{poly}(\ell,D,\log q,\log(1/\delta))\,\exp(O(S)).
\]
The running-time bound uses a supplied upper bound for \(S\) in place of \(S\); in particular it gives a single polynomial-time algorithm for each promised bound \(S\le C\log(\ell+D+\log q)\) with fixed \(C\). The arithmetic may internally simulate a finite extension using base-field operations, but the recovered formula has explicit native charts and junctions. No extension-field oracle is used. Conversely \(\Omega((q^{w_{\min}}-1)^{-1}\exp(3S/4))\) native product queries are necessary for fixed success, even for clean cycles with fixed known order and widths. Thus the polynomial-query boundary is \(S=O(\log\text{explicit size})\), up to absolute constants in polynomial degree. The upper bound does not include unknown marks at small native fields.

## Native path probes survive small fields

Take a path product of independent uniform base-field matrices with successive widths \(a_0,\ldots,a_k\). Let \(L\) be any nonzero linear functional on its rectangular product, with coefficients allowed in an extension field. Condition on all but the last factor. The remaining linear functional is nonzero whenever one chosen nonzero row of \(L\)'s coefficient matrix survives the preceding path; choose coefficient indexing by writing \(L(M)=\operatorname{tr}(H M)\), so the conditioned coefficient is \(H M_1\cdots M_{k-1}\). For each next native matrix with width \(a_j\), a nonzero row over the extension gives a nonzero base-linear functional on each independent native column. Its output vanishes on a fraction at most \(1/q\) of the columns; the whole row vanishes with probability at most \(q^{-a_j}\). Conditional on a nonzero last functional, at least one scalar coefficient is nonzero, and the result is nonzero with probability at least \(1-1/q\). Hence
\[
          \Pr[L(M_1\cdots M_k)\ne0]\ge
           (1-1/q)\prod_{j=1}^{k-1}(1-q^{-a_j}).
\]
For an independent product of \(t\) paths, any nonzero form multilinear in their endpoint products is hit with probability at least the product of these bounds: expose one path at a time and at each step choose a nonzero coefficient linear functional of the still nonzero remaining form. Empty paths contribute a fixed identity and can be eliminated from the form before applying the argument.

In every local three-site test, the remaining sites form at most three paths. Thus each nonzero clean coefficient functional is hit with probability at least \(2^{-3}\exp(-4S/3)\), using \(-\log(1-x)\le 4x/3\) for \(x\le1/4\). The bound is valid regardless of the unknown base-field charts because uniform raw vectors become independent uniform physical matrices. Given a clean probe image of dimension at most \(M\), sample \(O((M+\log(1/\delta))\exp(4S/3))\) native product rows. Until rank \(M_{\rm true}\) is reached, choose any nonzero functional in the current annihilator of the clean image; the next sample leaves that annihilator with the stated minimum probability. A geometric-sum or binomial-tail bound yields full rank with probability at least \(1-\delta\). The algorithm does not need to know that image or \(S\) exactly: since accepted product widths determine \(S\) only afterward, run geometrically increasing budgets up to a promised bound on \(S\); a precise fully adaptive stopping rule is not asserted.

## Perform the generic operations on measured rows, not on the oracle

For an edge or chart test, measure all raw coefficients on the at most three distinguished sites against the sampled native product rows on the rest. Compute over a finite extension \(K/F\) large enough for all previous generic steps. The resulting observed arrays are already available, so stacked references, row compression, rank completion, local root extraction, idempotents and action verification over \(K\) call no extension oracle. From the full sampled row family, take generic \(K\)-linear compression for the square reference prefix used in the old proof; retain the entire sampled family for the edge rejection test. On the clean image it is injective with high probability as before. This substitution retains every proof based on a clean kernel and a stacked reference; ranks are unchanged under scalar extension.

Use the [unknown-order edge finder](RECTANGULAR-UNKNOWN-ORDER-ARITHMETIC.md) with the known marked labels. To recover widths without random verification of arbitrary black-box errors, inspect only a **safe passive mark**, now recognized from the recovered order. For a real edge \(R,X\), any nonzero common clean anchor \(c\) at a safe \(C\) gives a true frozen coefficient map on \(R\otimes X\) of rank \(d_Rd_X/p_{\rm true}^2\) because the fused product followed by the clean nonadjacent-site map is injective on the product output. Any passing trial with contracted width \(p\) factors this map through dimension \(d_Rd_X/p^2\); hence \(p\le p_{\rm true}\). The true width passes. Therefore take the largest passing width at a safe mark. At most one edge is not safe at either mark for \(\ell\ge7\), and its width follows from a neighboring recovered width and the shared raw dimension. For \(\ell=6\), querying the complete coefficients costs only \(D^6\); one can run all orders and widths over the extension and check residuals exactly on the full array.

Recover each physical chart \(\widehat M:V_K\to M_{p,b}(K)\) with the selected order and widths over \(K\). It differs from the genuine native chart \(M\) by a sandwich \(L M R\). Its observable left action algebra
\[
 \widehat M^{-1}\{Z\mapsto A Z:A\in M_p(K)\}\widehat M
      = M^{-1}\{Z\mapsto A Z:A\in M_p(K)\}M
\]
is therefore defined over \(F\). Compute its base-field part by expanding linear membership equations in an \(F\)-basis of \(K\) and requiring all unknown operator entries to lie in \(F\). This recovers the concrete native copy of \(M_p(F)\).

Use a random native algebra element with a simple native eigenline and the same polynomial idempotent extraction as in the known-order algorithm; the second-moment argument is valid for every \(q\ge2\). Its primitive idempotent is a rank-one left projector, with image dimension \(b\). Choose a native basis \(u_j\) of the image and \(p\) algebra elements \(A_i\) such that the transported vectors \(A_i u_j\) form a basis of \(V\). In the genuine physical chart the idempotent's image consists exactly of matrices \(v a^{\mathsf T}\) for one native \(v\); the \(p\) native vectors \(A_i v\) form a basis with constant sampling probability. Sending \(A_i u_j\) to \(E_{ij}\) gives a literal native sandwich chart. This descent does not require access to the original chart, or that the invertible \(K\)-matrices \(L,R\) be defined over \(F\).

Recover junctions with these native charts. The complementary path has one free marked site and variables in at most two independent native paths around it. Given any nonzero physical marked coefficient matrix, the two independent products preserve a nonzero resulting coefficient by the same multilinear path lemma. Then random native endpoint vectors \(u,v\) give a nonzero scalar with conditional probability at least \((1-1/|F|)^2\). Thus oversampling yields an injective clean junction map by the span argument. The ratio selection works on the resulting tall map. For global scale, one marked free site leaves a single full native path, whose probing bound again gives full column rank. Exact majority-rank comparison fixes the scalar. All oracle arguments in these stages are native. One can take extension degree polynomial in \(\log(\ell+D+\delta^{-1})+\log|F|\); no cost exponential in \(\ell\) appears from extension simulation.

## Matching information bound from clean rectangular charts

Choose independent uniform invertible native charts at all sites. Any fixed tuple of nonzero raw queries gives independent nonzero uniform physical matrices. Start propagating a row at a column of minimum width \(w_{\min}\). At the transition from \(a\ge2\) to \(b\ge2\), a nonzero row is killed with probability
\[
            \frac{q^{(a-1)b}-1}{q^{ab}-1}
              =q^{-b}\,\frac{1-q^{-(a-1)b}}{1-q^{-ab}}
              \ge \frac34 q^{-b}.
\]
A union bound over all nonzero initial rows gives
\[
 \Pr[\text{nonzero product}]\le
                   (q^{w_{\min}}-1)\exp(-3S/4).
\]
This also bounds striking a nonzero trace. Until the first nonzero reply, any adaptive algorithm follows one fixed all-zero path after fixing its coins. A union bound on that path bounds the probability of leaving that path before \(Q\) queries by \(Q(q^{w_{\min}}-1)\exp(-3S/4)\). The uniform orbit contains at least \(|GL_{d_i}(F)|\) distinct tensors as seen by varying just one chart: the complementary path can realize any coordinate matrix in the reverse rectangular format. Guessing a complete clean tensor on the all-zero answer path thus succeeds with at most the reciprocal orbit size. If \(S\) exceeds every constant multiple of \(\log(\ell+D+\log q)\), then \(q^{w_{\min}}\le \ell/S\), and the lower bound is superpolynomial.

## Scope

This compares a worst-case clean lower bound with an upper bound that also tolerates the sharp two-mark corruption radius, even when the cyclic order and widths are unknown. The upper theorem is for a supplied \(S\)-budget and known marks. It gives a native scalar-oracle query threshold for ordinary trace products, not an arithmetic lower bound for matrix multiplication, a new tensor-rank count, or an extension of any cryptographic statement. The proof and native chart descent were independently audited on the Mac. The exact F₂/F₄ fixture independently replayed the path census; the native descent fixture additionally verifies the base algebra and literal sandwich in a genuinely extension-valued case. These fixtures do not implement the full decoder.
