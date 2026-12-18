# Two exact restrictions of the even LITA formula

Write \(N=2d\), \(d\ge4\), and let
\(R=N^3/3+3N^2+17N/3+4\). Starting with the
[even LITA identity at the pinned revision](https://github.com/khoruzhii/lita/blob/1486ce42b393f689f509ecd79717f8bc98a9d57b/scripts/lita.py),
the following restrictions give rational product counts

\[
\begin{aligned}
 \langle N-1,N,N\rangle&\quad R-7d,\\
 \langle N-2,N,N\rangle&\quad R-16d-1.
\end{aligned}
\]

The argument assumes the starting identity. The files in this directory
can also be checked directly, with no reliance on that identity. These
are upper bounds. Some small instances have better known algorithms.

## Notation

The input matrices occur in the order \(\operatorname{tr}(ABC)\).
Use zero-based indices, \(r=2\), anchor 0, special index \(s=d\) and
\(t=d-2\). In the upstream generator let \(X_0,X_1,X_2,X_3\) be the
four signed blocks returned by `signed_entry`. The two right blocks
are negated. Use \(a,b,c,h\) for the corresponding adjusted entries
\(Y_0,Y_1,Y_2,Y_3\) returned by `entry`, always on the indicated input.
Define

\[
 P=a+c,\quad Q=b+h,\quad S=c+h,\quad D=a+b,\quad
 p_{ij}=b_{ij}+c_{ji}-g,\quad u_i=b_{ii}+g.
\]

Thus \(P+Q=S+D\). At ordinary indices,
\(P_{ii}=S_{ii}=0\) and \(Q_{ii}=D_{ii}=u_i\). With weights one
on ordinary vertices and \(-t\) on s, each row of S and D and each
column of P and Q sums to zero with those weights. These identities
follow directly by summing the adjusted entries. For example
\(S_{ij}=X_2(i,j)+X_3(i,j)-\mathrm{column0}_j-\mathrm{column1}_j\),
and the signed row sums and the weighted sum of the two column corrections
vanish. For P, the analogous row correction is \(-\rho_i\).

Let \(\beta=e_r-e_{d+r}\), \(\alpha=e_r+e_{d+r}\). The two directions
are orthogonal. The basis change in [construct.py](construct.py) makes
these restrictions coordinate deletions. Its matrices satisfy
\(P_{\rm basis}^{\mathsf T}Q_{\rm basis}=I\), with columns
\(P_{\rm basis}[:,d+r]=\beta\) and \(Q_{\rm basis}[:,r]=\alpha\).

## First restriction

Impose \(C\beta=0\). The row component of A in direction \(\beta\)
then contributes zero to the trace, so choose it to satisfy

\[
 S_{rj}(A)=p_{rj}(A)=0\quad(j\ne r\text{ ordinary}),\qquad
 S_{0r}(A)=p_{sr}(A)=0.
\]

These are N independent equations on N free coordinates. For the variation
\(\delta A=\beta(x,y)^{\mathsf T}\), with x and y the two d-entry halves,
the first equations change by \(-x_j+y_j\) and \(x_r-y_j\), and the
anchor equation changes by \(x_r-y_r\). The calibration g does not change
since r avoids 0 and 1. In the common kernel all coordinates are equal,
whereupon the last equation changes by \(y_r\). This proves invertibility.
By closure \(S_{rs}(A)=0\). On C, the equal physical columns imply
\(S_{ir}(C)=D_{ir}(C)=0\) for every i, including s.

For counting, number the twelve entries on the directed ordinary edge
\(i\to j\) from 0 to 11 in the order of `_ordinary_edges`. Number the
26 boundary entries at r from 0 to 25 in `_boundary_edges`. No edge in
the following count is the exceptional edge \(0\to1\).

| Vanishing factor | Edges | Offsets | Count |
| --- | --- | --- | --- |
| C | \(j\to r\), all ordinary \(j\ne r\) | 1, 4, 6 | \(3(d-1)\) |
| C | boundary r | 8, 11 | 2 |
| A | \(r\to j\), all ordinary \(j\ne r\) | 0, 3, 4, 11 | \(4(d-1)\) |
| A | \(0\to r\) | 0, 3 | 2 |
| A | boundary r | 1, 12, 17 | 3 |

The boundary A factors are proportional to \(S_{rs}, p_{sr}\) and
\(p_{sr}-S_{rs}\), respectively. These disjoint deletions save \(7d\).

## Second restriction

Now also impose \(\alpha^{\mathsf T}A=0\), which is compatible with the
previous free variation since \(\alpha^{\mathsf T}\beta=0\). On A we have
\(P_{rj}=Q_{rj}=0\) for all j, including s, since \(\rho_r=0\).
Thus \(D_{rj}=0\) by the first restriction, and \(u_r=0\).
On C the free column component in direction \(\alpha\) is chosen by

\[
 Q_{jr}(C)=p_{jr}(C)=0\quad(j\ne r\text{ ordinary}),\qquad
 P_{r0}(C)=p_{sr}(C)=0.
\]

For \(\delta C=(x,y)\alpha^{\mathsf T}\), the first two changes are
\(-x_j-y_j\) and \(-x_j-y_r\), and the anchor change is \(-x_r-y_r\).
Their common kernel has all x entries equal and \(y=-x\). There the last
change is \(x_r\). This again proves invertibility. On C we get
\(P_{jr}=0\) for \(j\ne r\) from \(S+D=P+Q\). Column closure for P
gives \(P_{sr}=0\), so \(Q_{sr}=0\) as well. In fact \(Q_{rr}=u_r=0\)
on C by \(S_{rr}=D_{rr}=P_{rr}=0\).

| Vanishing factor | Edges | Offsets | Additional count |
| --- | --- | --- | --- |
| A | \(r\to j\), all ordinary \(j\ne r\) | 1, 6, 8, 9 | \(4(d-1)\) |
| A | \(0\to r\) | 10 | 1 |
| A | boundary r | 2, 4, 5 | 3 |
| C | \(j\to r\), all ordinary \(j\ne r\) | 2, 5, 7, 9, 10 except the already counted offset 10 for \(j=0\) | \(5(d-1)-1\) |
| C | \(r\to0\) | 7, 10 | 2 |
| C | boundary r | 6, 9, 13, 18 | 4 |

For the last row the boundary C factors are proportional to \(Q_{sr}\),
\(P_{sr}\), \(p_{sr}\) and \(D_{sr}-p_{sr}\). The second restriction
saves another \(9d\).

Finally, the surviving terms at \(0\to r\) offset 11 and \(r\to0\)
offset 5 share both A and C factors up to their scalar weights. On A
they reduce to \(p_{0r}=Q_{0r}\), using \(p_{r0}=S_{0r}=0\) and
\(b_{r0}=c_{r0}\). On C they reduce to \(D_{r0}=p_{r0}\), using
\(p_{0r}=P_{r0}=0\) and \(b_{0r}=c_{0r}\). Add their weighted B forms
to save one more product. The function `merge_anchor` checks both equalities
on the generated factors before combining them.
