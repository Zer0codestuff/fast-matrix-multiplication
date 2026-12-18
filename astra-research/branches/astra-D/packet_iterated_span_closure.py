"""Iteratively coalesce packets whose full spans meet in any one factor."""
from pathlib import Path
from fractions import Fraction as Q
from verify_tensor import read
from invariant_gauge import val3,norm
from collections import Counter
import json,itertools,contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
 from packet_external_lines import span
 from packet_smith_barrier import parts,smith_part
P=65521
f=Path('../astra-A/FMM-A36-target-first-scheme.json');dims,T,_,_,h=read(f)
T=[norm(a,w) for w,*a in T]
D3=[len(T[0][1]),len(T[0][1]),len(T[0][1])]
n,m,p=dims;N=[n*m,m*p,p*n]
def mr(G):
    U={}
    for v in G:
        a={i:int(z)%P for i,z in v if int(z)%P}
        while a:
            i=min(a);c=a[i]
            if i not in U:
                s=pow(c,-1,P);U[i]={j:b*s%P for j,b in a.items()};break
            for j,b in U[i].items():
                q=(a.get(j,0)-c*b)%P
                if q:a[j]=q
                else:a.pop(j,None)
    return len(U)
def init(I):
    out=[]
    for ax in range(3):
        F=[T[i][1][ax] for i in I];_,K=span(F)
        z=[F[j] for j in K]
        B=0
        for v in z:
            for j,_ in v:B|=1<<j
        out.append((z,B,mr(z)==len(z)))
    return out
def contact(A,B):
    for k,((W,w,p),(X,x,q)) in enumerate(zip(A,B,strict=True)):
        if not w&x:continue
        if len(W)==len(X)==1:
            if W[0]==X[0] or W[0]==[(i,-v) for i,v in X[0]]:return k
            continue
        if p and q and mr(W+X)==len(W)+len(X):continue
        _,ind=span(W+X)
        if len(ind)<len(W)+len(X):return k
    return None
def run():
    group=[[i] for i in range(len(T))];table=[init(group[0]) for _ in range(len(T))]
    for i,x in enumerate(group):table[i]=init(x)
    trace=[]
    N=len(group)
    while True:
        changed=False
        for i in sorted(range(N),key=lambda j:-len(group[j])):
            if not group[i]:continue
            for j in range(N):
                if not group[j] or i==j:continue
                if len(group[i])==len(group[j])==1 and j>i:continue
                x=contact(table[i],table[j])
                if x is None:continue
                trace.append((group[i],group[j],x))
                group[i]=sorted(group[i]+group[j]);group[j]=[]
                table[i]=init(group[i]);changed=True
        if not changed:break
    return [g for g in group if g],trace
G,trace=run();rows=[]
for I in G:
    bad=[i for i in I if val3(T[i][0])<0]
    if not bad:continue
    M=[smith_part(T,I,N,j) for j in range(3)]
    d=-sum(val3(T[i][0]) for i in bad)
    q=max(a+b for a,b in M);r=max(2*a+b for a,b in M)
    rows.append(dict(group=I,dirty=bad,deficit=d,LB_dirty=q,LB_deficit=r,modes=M))
R=dict(sha=h,sizes=dict(Counter(map(len,G))),defective_packets=rows,trace=trace,global_LB=[sum(r[k] for r in rows) for k in ('LB_dirty','LB_deficit')])
Path('packet_iterated_span_closure_result.json').write_text(json.dumps(R,indent=2)+'\n')
print(R['sizes'],R['global_LB'])
for b in rows:
    if b['LB_dirty']<len(b['dirty']) or b['LB_deficit']<b['deficit']:print(b)
