"""Integer-only inner operations with integer divisions only at output."""
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as F
import json,sys,random
from eval_fmm_circuit import Factorization

def prod_int(cert,A,B):
 J=json.loads(Path(cert).read_text());env=Factorization(cert);m,n,p=env.shape;D=J['integer_denominator'];assert D>0
 weights=[w*D for w in env.W];assert all(w.denominator==1 for w in weights);u=[int(w) for w in weights]
 F0=env.factors
 def graph(S):
    out=[None]*S.n
    for op,a,b in S.nodes[S.n:]:
        if op=='scale':assert b.denominator==1;out.append((op,a,int(b)))
        else:out.append((op,a,None))
    return out
 h=[graph(S) for S in F0]
 def forward(S,nodes,values):
    U=list(values);assert len(U)==S.n
    for op,a,b in nodes[S.n:]:U.append(U[a]*b if op=='scale' else sum(U[j]*s for j,s in a))
    return [s*U[i] for i,s in S.outputs]
 x=forward(F0[0],h[0],(a for row in A for a in row));y=forward(F0[1],h[1],(b for row in B for b in row));z=defaultdict(list)
 for (i,s),a,b,c in zip(F0[2].outputs,x,y,u,strict=True):z[i].append(s*a*b*c)
 H=h[2];n0=F0[2].n
 for i in range(len(H)-1,n0-1,-1):
    if not z[i]:continue
    op,a,b=H[i];q=sum(z[i]);
    if op=='scale':z[a].append(b*q)
    else:
        for j,s in a:z[j].append(s*q)
 out=[divmod(sum(z[i]),D) for i in range(n0)];assert all(r==0 for q,r in out)
 return [[out[j*m+i][0] for j in range(p)] for i in range(m)]
if __name__=='__main__':
 fn=sys.argv[1];m,n,p=json.loads(Path(fn).read_text())['format'];rng=random.Random(277)
 for x in range(3):
    A=[[rng.randrange(-11,12) for k in range(n)] for i in range(m)];B=[[rng.randrange(-11,12) for j in range(p)] for k in range(n)]
    want=[[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(p)] for i in range(m)]
    assert prod_int(fn,A,B)==want
 print(fn,': three exact integer matrix products passed; every inner multiplier integral.')
