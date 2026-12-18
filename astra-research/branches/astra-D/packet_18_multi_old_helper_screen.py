"""One-axis quotient rank screen for 8 simple-pole atoms plus two clean terms."""
from pathlib import Path
from itertools import product,combinations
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
def lift(ax,F):
    B=P.U[ax]
    R={}
    for i,b in enumerate(B):
        X=[z%3 for z in b];Y=[int(j==i) for j in range(len(B))]
        for k,(A,C) in R.items():
            w=X[k]
            if w:X=[(x-w*a)%3 for x,a in zip(X,A)];Y=[(y-w*c)%3 for y,c in zip(Y,C)]
        k=next(j for j,x in enumerate(X) if x);w=X[k]
        R[k]=([w*z%3 for z in X],[w*z%3 for z in Y])
    V=[];ext={}
    for f in F:
        x=[0]*len(B[0]);y=[0]*len(B)
        for i,v in f:x[i]=v%3
        for k,(A,C) in R.items():
            w=x[k]
            if w:x=[(y-w*a)%3 for y,a in zip(x,A)];y=[(b+w*c)%3 for b,c in zip(y,C)]
        coef=(P.PW[ax]@np.asarray(y,dtype=np.int64)%3).tolist()
        u=[]
        for k,a in ext.items():
            c=x[k]; u.append(c)
            if c:x=[(v-c*z)%3 for v,z in zip(x,a)]
        if any(x):
            k=next(i for i,v in enumerate(x) if v);w=x[k]
            ext[k]=[w*v%3 for v in x];u.append(w)
        V.append((coef,u))
    return [c+u+[0]*(len(ext)-len(u)) for c,u in V]

def updated(ids):
    C=[T[j] for j in ids]
    U=[lift(k,[v[k] for w,v in C]) for k in range(3)]
    d=tuple(len(x[0]) for x in U)
    A=np.zeros(d,dtype=np.int64)
    A[tuple(slice(0,m) for m in P.ZZ.shape)]=(P.ZZ//3)%3
    for (w,_),V in zip(C,zip(*U)):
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
def check_necessary(ids,d,H,envelopes):
    ranks=compute(H,envelopes);Q=double_projections(H);b=len(ids)+1
    reasons=[]
    if max(ranks)>b:reasons.append(f'one exterior flattening exceeds {b}')
    for (i,j),rr in Q.items():
        rank_lb=max(0,ranks[i]+ranks[j]-b)
        if min(rr[i],rr[j])<rank_lb:
            reasons.append(f'double quotient on {i},{j} too small: Sylvester lower {rank_lb} on both exterior axes')
    return dict(helpers=ids,ambient_shape=d,ranks=ranks,doubles={str(k):v for k,v in Q.items()},excluded=reasons)
if __name__=='__main__':
    from sys import argv
    ns=[int(x) for x in argv[1:]] or [4,5]
    caches={c:{j:updated(j) for j in combinations(helpers,c)} for c in ns}
    O={c:[] for c in ns}
    for i,(k,L) in enumerate(D.GG.items()):
        r=D.test(i,k,[*D.L0.values(),*L],include_rows=True)
        if r:
            for c,cache in caches.items():
                tests=[check_necessary(j,d,X,r['envelope_rows']) for j,(d,X) in cache.items()]
                e=dict(extension=i,helpers=tests,not_excluded=[x for x in tests if not x['excluded']])
                print(c,i,len(e['not_excluded']),flush=True)
                O[c].append(e)
    for c,out in O.items():
        Path(f'packet_18_multi_old_helper_screen_{c}_result.json').write_text(json.dumps(dict(sha=h,helpers=helpers,rows=out),indent=2)+'\n')
