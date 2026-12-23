# Work count in the reverse derivative schedule

This note makes explicit the gate count used when rotating a largest input bank into the output in [Section 2](README.md#2-spatially-forced-local-products). It does not change the theorem, constants up to absolute factors, or replay.

A reverse pass sends one scalar back along each retained forward message. Its addition count must **not** be charged one per message: the number of messages need not be bounded by arithmetic work. Instead, prune the primal scalar SSA graph to the ancestors of the prescribed outputs, and introduce one unary sink for each prescribed output. Treat copies, sends, and receives as unary identity nodes. Write \(B\) for the number of binary gates, \(U\) for the other unary nodes, \(O\) for the unary output sinks, and \(P\) for input or constant source nodes. In the pruned graph every nonsink has at least one outgoing operand occurrence. The number of additions needed to collect adjoints at all these nodes is bounded by
\[
  \sum_{\text{nonsink }v}(\operatorname{outdeg}(v)-1)
  = (2B+U+O)-(B+U+P)
  = B+O-P\le B+O.
\]
If a producer has one outgoing occurrence, its adjoint transfers without an addition. Repeated occurrences are counted as separate edges, as required. The extra derivative coefficients and their multiplications take a constant number of operations per original arithmetic gate, not per identity message. Reverse messages traverse the original distances in reverse order. Thus the rotated computation uses \(O(W+O)=O(W)\) arithmetic and \(O(E)\) word-distance energy. Here \(O\le xy\) and \(W=\Omega(xy)\) follows from the original full product's largest-mode flattening and the global mixed-derivative bound. Additional local scratch is permitted in this lower-bound reduction.

