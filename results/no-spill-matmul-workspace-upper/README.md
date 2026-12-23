# A faster exact no-spill schedule at every subquadratic workspace exponent

Consider ordinary square \(N\times N\) multiplication with random-access read-only inputs, final outputs written once and not read, and \(S=N^{2p+o(1)}\) writable scalar words in total, \(0<p<1\). There is no writable spill space. The standard equal-sided cached tile schedule costs \(N^{3-3p/4+o(1)}\) work. The growing-macro schedule below strictly improves that upper exponent for every \(0<p<1\). For \(0<p\le624/745\), a single rational macro shape gives
\[
  W\le N^{\,3-(34031/43056)p+o(1)}
       =N^{\,3-0.790389\ldots\,p+o(1)} .
\]
For \(p\ge p_*=0.8392867552\ldots\), where \(p_*^2+p_*^3/2=1\), it meets the exact existing work-space lower:
\[
  W=N^{\,3-p+p^2/4+o(1)}.
\]
At intermediate smaller workspace the new result is an upper, not an equality. The schedule can reread input words many times. It does not assert optimal traffic, a new asymptotic square exponent, or measured hardware performance.

The high-workspace fitting section is shared with the independently developed three-resource successor. The direct raw macro synthesis is also the basis of the [scalar trace result](scalar-trace/README.md). The new point here is that when a transformed child is itself too long, it can be split along its contraction index *after the macro*. It then pays direct synthesis only once per child coordinate. A nonproportional outer shape improves the exponent uniformly at low workspace.

## 1. Synthesize only the currently occupied child input chunk

Work on a single output tile of logarithmic shape \((p,b,p)\), \(b>p\), so its two operand mode sizes are \(N^G\) with \(G=b+p\), and its output tile has \(N^{2p}\) entries. Keep its writable tile accumulator. Use an outer exact split matrix multiplication formula on shape \(C=(a,c,a)\) with \(0\le a\le p,\ 0\le c\le b\). Each outer rank slot has two inner operands with exterior log-size
\(u=p-a\) and inner log-size \(b-c\). Let \(v=\min(b-c,p+a)\) be the inner size of a child chunk.

For each outer rank slot, keep one child output accumulator. Take its inner chunks in order. A transformed operand coordinate in the current child chunk is a linear combination of raw words taken from the corresponding coordinate positions of the outer blocks. Compute it directly, using read-only raw inputs. Both chunk operands fit because \(u+v\le 2p\); the child output size also fits, because \(2u\le2p\). The rank-efficient child multiply, its accumulation and the persistent output-tile accumulator together use only a constant multiple of \(N^{2p+o(1)}\) words. Its fixed-base recursive evaluation uses a geometric stack of typed banks, rather than a full transformed parent-sized operand.

For any one outer rank slot, across all chunks each transformed input coordinate is synthesized exactly once. In the first bank there are \(N^{(p-a)+(b-c)+o(1)}\) such coordinates, and each reads at most \(N^{a+c+o(1)}\) raw coefficient locations. Thus its direct formation costs \(N^{G+o(1)}\), not that much per chunk. The same holds for the second input. Accumulate all chunk products *inside the child* first, then apply the outer slot decoder once into the final tile accumulator. A direct decoder visits at most every tile entry once per slot, \(N^{2p+o(1)}\), bounded by the formation budget. Discard all child storage and proceed to the next outer slot. At the end emit the completed tile, one final write per entry.

Let \(\omega\) denote the exact rectangular exponent. There are \(N^{\omega(a,c,a)+o(1)}\) outer rank slots. Formally one obtains the slots from fixed-base split seeds and tensors their constant matrices, with physical-index padding. For positive real logarithmic dimensions, approximate the shape by taking a sufficiently large fixed base and integer sides, then powers; rounding yields arbitrary small fixed exponent slack. Coefficients of an outer tensor-power reader or decoder are products of a logarithmic number of fixed constants and may be formed on demand. Over rings use integer split seeds; each constant factor acts by a fixed additive circuit, and child products keep the left–right order. This adds only subpolynomial work and no matrix-shaped coefficient storage. These are formal scalar-work claims, not a practical size or bit-complexity statement.

The tile-work exponent is at most
\[
 \omega(a,c,a)+
 \max\{G,\ b-c-v+\omega(u,v,u)\}.                              \tag{1}
\]
The complete square problem has \(N^{2-2p+o(1)}\) tiles, so add \(2-2p\). Raw words outside the current tile remain immutable. The packed or restored-input models are not used.

## 2. A nonproportional macro for the low-workspace regime

Assume first \(b\ge(745/624)p\). Take
\[
 a=p/12,\qquad d=(p-a)^2/(4(p+a))=121p/624,\qquad
 c=d-a=69p/624 .
\]
Here \(a+c=d\le b-p\), so \(v=p+a\) and \(u=p-a\). In the rectangular exponent \( \omega(u,v,u)=v+u+u^2/(4v) \) because \(v\ge u\). Therefore the child chunk term in (1) is
\[
 b-c-v+\omega(u,v,u)=b-c+p-a+d=G.
\]
The outer shape has \(c>a\), so \(\omega(a,c,a)=c+a+a^2/(4c)\). Here \(a^2/(4c)=13p/828\), giving
\[
 W_{\rm tile}\le N^{\,G+(9025/43056)p+o(1)} .
\]
For square \(b=1\), add \(2-2p\) to obtain the displayed constant. For symmetric exterior framework with any \(b>p\), the same local bound applies in the indicated ratio regime.

## 3. Proportional transition and exact high-workspace regime

Set \(w=\omega(p,b,p)=G+p^2/(4b)\), and let \(a=fp,\ c=fb\). Up to
\(f_*=(b-p)/(b+p)=1-2p/G\), still \(v=p+a\). Formula (1) becomes
\[
 W_{\rm tile}\le N^{\max\{G+fw,\;
   G+fp^2/(4b)+p(1-f)^2/[4(1+f)]\}+o(1)}.                  \tag{2}
\]
At \(f=0\) the second term is \(G+p/4\) and the first is \(G\). The second strictly decreases throughout \(0\le f\le f_*\): its derivative is \(p/4\) times
\[
 p/b-(1-f)(3+f)/(1+f)^2 .
\]
The subtracted factor decreases in \(f\) and at \(f_*\) equals \((p/b)(2+p/b)\), strictly larger than \(p/b\). The first term strictly increases. Until \(f_*\), their intersection is the unique positive solution of
\[
     4Gf(1+f)=p(1-f)^2 .
\]
Use that solution if it is inside the allowed interval, otherwise use \(f_*\). A sufficiently small fixed positive \(f\) always reduces the old square-chunk work exponent, including between \(624/745\) and the exact high-workspace threshold. The square endpoint \(p=1\) is the fully resident known algorithm.

At \(f=f_*\) a whole child fits without chunking. Its work is \(N^{(1-f_*)w+o(1)}\), so (1) attains \(w\) exactly provided \(G+f_*w\le w\), equivalent to \(G^2\le2pw\). At square \(b=1\), this is \(1\le p^2+p^3/2\). The [public work/workspace lower](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/4b15cc84fa9f5ceb82068eef683f6f09e25ea76e/results/matmul-writable-workspace) gives exactly \(3-p+p^2/4\) after summing output tiles. Hence the arithmetic exponent there is sharp even though raw whole-tile operands may not fit. The three-resource question remains: direct synthesis performs up to \(N^G\) raw work and reads per macro label. The known ideal full-tile joint lower at optimal arithmetic would instead allow a read exponent corresponding to \(N^{2p}\) per label; we do not claim that smaller budget.

For a rectangular output tile with wire exponents \(u,b,v\), put \(g=u+v\), \(G=\max(u+b,v+b,g)\), and \(w=\omega(u,b,v)\). The same whole-child case is valid whenever \(G^2\le g w\): choose the proportional outer fraction \(1-g/G\), so the child operand banks fit \(N^g\) and direct synthesis plus decoding costs at most the ordinary tile work exponent \(w\). In the ambient rectangle the output tiling factor is unchanged. This criterion applies even when the complete raw tile operands themselves do not fit. It gives a sharp work/space upper when combined with the published balanced output-reader lower.

## Prior and replay

The exact rectangular exponent and fixed-base seed availability are prior: [Vassilevska Williams](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf), [OpenAI's all-field square theorem](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), and [Uznański's integer split upper](https://github.com/izulin/thinmatmul/blob/f0ff8b1c08585df3914ebe0dfd036a4f5131fe49/main.tex). [Dayton–Baker Partial Strassen](https://arxiv.org/abs/2610.08929) analyzes a different recursive scheme, [Dumas–Grenet](https://doi.org/10.1016/j.jsc.2025.102523) permit reversible overwrite and output accumulation, and [Morrison Orozco–Sheffield–Williams §4.3](https://arxiv.org/html/2610.24377v1) supply additional writable dirty memory. The classical input-query tradeoff has a different cost measure. A fresh arXiv/GitHub/2025–26 comparison checked these exact model distinctions; the proposed advance is a new no-spill arithmetic upper, not faster wall time.

Run `bash replay.sh` for the literal ordered chunk schedule and scalar trace checks, with noncommuting ring-block values and exact exponent arithmetic. Its small Strassen fixture verifies implementation, not the limiting exponent.
