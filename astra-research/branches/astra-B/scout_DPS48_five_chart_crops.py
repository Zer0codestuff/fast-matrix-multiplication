"""Exact induced one-axis cropping of a 5D family, invariant ray compatibility."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter,defaultdict
from itertools import product
from scout_DPS48_five_chart_arithmetic import A,B,C,evaluate
from projective_public import primitive
from slp_tools import tensor_ok
import json,time,sys

def factors(x):
    Y=[x[4*i:4*i+4]for i in range(4)];r=next(i for i,R in enumerate(Y)if any(R));c=next(j for j,v in enumerate(Y[r])if v)
    u=tuple(Y[i][c]for i in range(4));v=Y[r];w=Y[r][c]
    if any(w*Y[i][j]!=u[i]*v[j]for i,j in product(range(4),repeat=2)):return None
    return tuple(primitive(Q)[0]for Q in (u,v))
def groups(V):
    X=(defaultdict(set),defaultdict(set))
    for j,T in enumerate(V):
        f=factors(T)
        if f is None:continue
        for a,k in zip(X,f,strict=True):a[k].add(j)
    return X
def tally(A,B):
    from itertools import chain
    win=(0,(),[]);best=0
    Y=(*B,None)
    for a in (*A,None):
        for b in Y:
            if a is not None and b is not None and not sum(x*y for x,y in zip(a,b,strict=True)):continue
            R=A.get(a,set())|B.get(b,set())
            if len(R)>best:best=len(R);win=(best,[a,b],sorted(R))
    return win
def run():
    T=[F(0),F(1,16),F(-1,16),F(1,4),F(-1,4)]
    X=[F(1),F(-1),F(2),F(1,2)]
    U=[];tm=time.monotonic();best=[0]*3
    for v in X:
        AA={(s,t):groups(evaluate(A,(s,t,F(0),F(0)),v,0))for s,t in product(T,repeat=2)}
        BB={(s,t):groups(evaluate(B,(F(0),F(0),s,t),v,1))for s,t in product(T,repeat=2)}
        for U0,V0 in product(AA,BB):
            pts=(*U0,*V0)
            a,b=AA[U0],BB[V0];c=groups(evaluate(C,pts,1,2))
            if a==None or b==None:continue
            R=[tally(*Q)for Q in ((a[0],c[0]),(a[1],b[0]),(b[1],c[1]))]
            if any(w[0]>z for w,z in zip(R,best,strict=True)):
                u=dict(params=list(map(str,(*pts,v))),axis_omissions=[w[0]for w in R],cert=R)
                U.append(u);best=[max(z,w[0])for z,w in zip(best,R,strict=True)]
                print(u,time.monotonic()-tm,flush=True)
                Path('DPS48-FIVE-CHART-CROPS.json').write_text(json.dumps(U,indent=2)+'\n')
        print(str(v),best,time.monotonic()-tm,flush=True)
if __name__=='__main__':run()
