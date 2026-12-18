"""Finite field tangent-completion test for five dirty summands in the 6-term cluster."""
from itertools import product,combinations
from pathlib import Path
from collections import Counter
import contextlib,io,json
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_principal_rank2 import chart
def echelon(T):
    R={}
    for t0 in T:
        t=list(t0)
        for j,r in R.items():
            w=t[j]
            if w:t=[(a-w*b)%3 for a,b in zip(t,r)]
        if any(t):
            j=next(i for i,v in enumerate(t) if v);w=t[j]
            R[j]=tuple(w*x%3 for x in t)
    # canonical reduced to cache rank-one spans
    for j in sorted(R,reverse=True):
        t=R[j]
        for k,r in R.items():
            if k<j and r[j]:
                w=r[j];R[k]=tuple((a-w*b)%3 for a,b in zip(r,t))
    return tuple(R[k] for k in sorted(R))
def projective(r):
    for t in product(range(3),repeat=r):
        if next((a for a in t if a),0)==1:yield t
def is1(flat,n,m):
    i=next((k for k,u in enumerate(flat) if u),None)
    if i is None:return False
    r,c=divmod(i,m)
    w=flat[i]
    for j in range(r+1,n):
        v=flat[j*m+c]
        for k in range(m):
            if (flat[j*m+k]*w-v*flat[r*m+k])%3:return False
    return True
def span1(B,n,m):
    out=[]
    for p in projective(len(B)):
        u=tuple(sum((c*g[i] for c,g in zip(p,B) if c))%3 for i in range(n*m))
        if is1(u,n,m):out.append(u)
    return len(echelon(out)),len(out)
def flatten(U,axis,dims):
    a,b=(axis+1)%3,(axis+2)%3
    r=[[0]*(dims[a]*dims[b]) for _ in range(dims[axis])]
    for t,v in U.items():r[t[axis]][t[a]*dims[b]+t[b]]=v%3
    return r
def choose_f4(R,dims):
    t0=[(0,0,0)]+[tuple(x if k==j else 0 for k in range(3)) for j in range(3) for x in range(1,dims[j])]
    F=flatten(R,1,dims);D=[(t[1],t[2]*dims[0]+t[0]) for t in t0];QA={}
    out=Counter();sample=None
    for x in product(range(3),repeat=len(D)):
        for (i,j),q in zip(D,x):F[i][j]=q
        X=echelon(F)
        if len(X)>4:
            out['too_large_flattening']+=1;continue
        if len(X)<4:
            out['lower_dim_needs_separate_test']+=1
            if sample is None:sample=dict(tangent=x,rank=len(X))
            continue
        if X not in QA:QA[X]=span1(X,dims[2],dims[0])
        b,l=QA[X];out[f'flat4_rowspace_rank_one_span_{b}']+=1
        if b==4 and sample is None:sample=dict(tangent=x,rank=len(X),rank_one_lines=l)
    return dict(multiplicities=dict(out),sample=sample,distinct_dim4_spaces=len(QA),coordinates=t0)

case=[65,117,147,306,287,270]
F=Path('../astra-A/FMM-A36-target-first-scheme.json');_,T,_,_,h=read(F)
T=[norm(f,w) for w,*f in T]
Q0=[chart([T[j][1][i] for j in case]) for i in range(3)];d=[len(x[0]) for x in Q0]
A=list(product(*(range(n) for n in d)))
Q1={}
for t in A:
    q=sum(int(T[j][0]*3)*Q0[0][i][t[0]]*Q0[1][i][t[1]]*Q0[2][i][t[2]] for i,j in enumerate(case) if i)%3
    Q1[t]=q
P=[dict(unrestricted=i) for i in range(3)]
for i in range(3):
    nn=[d[j]-(j!=i) for j in range(3)]
    def shape(t):return tuple(t[j]+(j!=i) for j in range(3))
    G={t:Q1[shape(t)] for t in product(*(range(r) for r in nn))}
    F=[echelon(flatten(G,j,nn)) for j in range(3)]
    rk=[len(j) for j in F]
    P[i]['flattening_ranks']=rk
    # If exactly three and ambient support equals row span, test rank-1 lines.
    for j,r in enumerate(rk):
        if r==3:
            P[i][f'axis_{j}_rank_one_span_in_image']=span1(F[j],nn[(j+1)%3],nn[(j+2)%3])[0]
print('shapes',d,'two high pole test',P,flush=True)
z=choose_f4(Q1,d);print('one high pole',z,flush=True)
out=dict(packet=case,sha=h,dims=d,one_high_pole=z,two_high_pole=P)
Path('packet_six_tangent_rank_result.json').write_text(json.dumps(out,indent=2)+'\n')
