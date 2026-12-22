"""Loop over all input basis pairs and output coordinates, independent of jet and tensor-expansion code."""
from pathlib import Path
from fractions import Fraction as Q
import json,itertools as it,sys
def verify(P):
    S=json.loads(Path(P).read_text())['formula']
    U=[[[Q(0) for _ in range(36)]for _ in S]for h in range(3)]
    for j,W in enumerate(S):
        for h,F in enumerate(W):
            for k,v in F:U[h][j][k]=Q(v)
    # Independent convolution grouped by input basis cross.
    WL=[[j for j,T in enumerate(U[0])if T[a]]for a in range(36)]
    for a,b in it.product(range(36),repeat=2):
        c=6*(b%6)+a//6 if a%6==b//6 else -1
        H=[(U[0][j][a]*U[1][j][b],j)for j in WL[a]if U[1][j][b]]
        for k in range(36):assert sum(v*U[2][j][k]for v,j in H)==(k==c),(P,a,b,k)
    return len(S),36**3
for f in sys.argv[1:]:
    print(f,*verify(f),flush=True)
