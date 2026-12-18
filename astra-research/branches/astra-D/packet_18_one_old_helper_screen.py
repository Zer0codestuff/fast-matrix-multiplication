"""One-axis quotient rank screen for 8 simple-pole atoms plus two clean terms."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import contextlib,io,json
from collections import defaultdict,Counter
import numpy as np
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 import packet_18_dual_envelope as D
P=D.P
F=Path('FMM-D13-313-35-dirty-scheme.json');d,T,_,_,h=read(F)
T=[norm(f,w) for w,*f in T]
Q0=json.load(open('packet_18_residue_result.json'))['rows'][1]['ids']
helpers=[j for j in Q0 if val3(T[j][0])>=0]
# Compact integer saturated basis into the ambient matrix spaces, mod3.
def rep(x):
    return int(x)%3
def lift(ax,f):
    B=P.U[ax]
    R={}
    for i,b in enumerate(B):
        X=[z%3 for z in b];Y=[int(j==i) for j in range(len(B))]
        for k,(A,C) in R.items():
            w=X[k]
            if w:X=[(x-w*a)%3 for x,a in zip(X,A)];Y=[(y-w*c)%3 for y,c in zip(Y,C)]
        k=next(j for j,x in enumerate(X) if x);w=X[k]
        R[k]=([w*x%3 for x in X],[w*y%3 for y in Y])
    x=[0]*len(B[0]);y=[0]*len(B)
    for i,v in f:x[i]=v%3
    for k,(A,C) in R.items():
        w=x[k]
        if w:x=[(y-w*a)%3 for y,a in zip(x,A)];y=[(b+w*c)%3 for b,c in zip(y,C)]
    coeff=(P.PW[ax]@np.asarray(y,dtype=np.int64)%3).tolist()
    if any(x):coeff.append(1)
    return coeff
def updated(j):
    w,F=T[j];V=[lift(q,x) for q,x in enumerate(F)]
    d=tuple(map(len,V))
    A=np.zeros(d,dtype=np.int64)
    A[tuple(slice(0,m) for m in P.ZZ.shape)]=(P.ZZ//3)%3
    # All projected external sectors start divisible before the floor;
    # interior is not used by this screen.
    A=(A+int(w)%3*np.einsum('i,j,k->ijk',*V))%3
    return d,A
def compute(H,envelopes):
    d=H.shape;r=[]
    for j in range(3):
        q,p=(j+1)%3,(j+2)%3
        F0=np.moveaxis(H,j,0)[P.ds[j]:]
        if (q,p)!=tuple(sorted((q,p))):F0=F0.transpose(0,2,1)
        def exp(v):
            x=np.zeros((d[q],d[p]),dtype=np.int64)
            x[:P.ds[q],:P.ds[p]]=np.asarray(v).reshape(P.ds[q],P.ds[p])
            return x.ravel().tolist()
        M=P.basis([exp(x) for x in envelopes[j].values()])
        R=[P.quotient(f.ravel(),M) for f in F0];r.append(len(P.echelon(R)))
    return r
def double_projections(H):
    T={}
    for i,j in product(range(3),repeat=2):
        if i>=j:continue
        X=P.sector(H,{i,j})
        T[(i,j)]=[len(P.echelon(np.moveaxis(X,k,0).reshape(X.shape[k],-1))) for k in range(3)]
    return T
def check_necessary(j,d,H,envelopes):
    ranks=compute(H,envelopes);Q=double_projections(H)
    reasons=[]
    if max(ranks)>2:reasons.append('one exterior flattening exceeds two')
    for (a,b),rr in Q.items():
        if min(ranks[a],ranks[b])>=2:
            reasons.append(f'independent exterior directions on two axes {a},{b}; double projection has rank <=1')
        if ranks[a]>=2 and ranks[b]>=1 and not max(rr):reasons.append(f'double quotient {a},{b} vanishes and {a} requires two independent outside factors')
        if ranks[b]>=2 and ranks[a]>=1 and not max(rr):reasons.append(f'double quotient {a},{b} vanishes and {b} requires two independent outside factors')
    return dict(helper=j,ambient_shape=d,ranks=ranks,doubles={str(k):v for k,v in Q.items()},excluded=reasons)
if __name__=='__main__':
    cache={j:updated(j) for j in helpers};out=[]
    for i,(k,L) in enumerate(D.GG.items()):
        r=D.test(i,k,[*D.L0.values(),*L],include_rows=True)
        if r:
            tests=[check_necessary(j,d,X,r['envelope_rows']) for j,(d,X) in cache.items()]
            e=dict(extension=i,helpers=tests,not_excluded=[x for x in tests if not x['excluded']])
            print(i,[(x['helper'],x['ranks']) for x in e['not_excluded']],flush=True)
            out.append(e)
    (Path('packet_18_one_old_helper_screen_result.json')).write_text(json.dumps(dict(sha=h,helpers=helpers,rows=out),indent=2)+'\n')
