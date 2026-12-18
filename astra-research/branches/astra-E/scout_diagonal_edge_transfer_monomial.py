"""Finite exact signed color permutation search on off-edge triangle coefficients."""
from collections import Counter,defaultdict
from itertools import product,permutations
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter
import json
from verify_abstract_triangle_packet_ranks import abstract
HERE=Path(__file__).resolve().parent

def run():
    t0=perf_counter();X=list(product(range(4),permutations(range(3),2)));Y=[((0,1),(1,2),(2,0)).index(e) if e in ((0,1),(1,2),(2,0)) else -1 for b,e in X];T=abstract(3);C=defaultdict(F)
    for w,V in T:
        for (i,u),(j,v),(l,t) in product(*V):
            if min(Y[i],Y[j],Y[l])>=0:C[Y[i],Y[j],Y[l],X[i][0],X[j][0],X[l][0]]+=w*u*v*t
    C={q:v for q,v in C.items() if v}
    P0=tuple(permutations(range(4)));A=defaultdict(list);D0=defaultdict(list)
    for q,w in C.items():
        p=q[:3];t=q[3:]
        if len(set(p))==1:D0[p].append((t,w))
        else:A[p].append((t,w))
    # Variables are role/edge-specific colour permutations.
    dom={t:set(range(24)) for t in range(9)};cons=[]
    for p,s in A.items():
        req=tuple(3*j+h for j,h in enumerate(p));Z=dict((t,abs(w)) for t,w in s)
        for j,k in enumerate(req):
            count=Counter((t[j],abs(w)) for t,w in s)
            dom[k]&={i for i in dom[k] if all(count[c,w]==count[P0[i][c],w] for c in range(4) for w in set(map(abs,Z.values())))}
    for p,s in A.items():
        req=tuple(3*j+h for j,h in enumerate(p));Z=dict((t,abs(w)) for t,w in s);D=[]
        for U in product(*(dom[k] for k in req)):
            if all(Z.get(tuple(P0[U[j]][c] for j,c in enumerate(t)),0)==v for t,v in Z.items()):D.append(U)
        cons.append((req,D))
    print('domain sizes',list(map(len,dom.values())),'constraint tuple counts',list(len(z) for q,z in cons),flush=True)
    stats=Counter();witness=[]
    def visit(E):
        while True:
            new=False
            for ids,C0 in cons:
                R=[p for p in C0 if all(p[j] in E[k] for j,k in enumerate(ids))]
                if not R:return
                for j,k in enumerate(ids):
                    S={p[j] for p in R}
                    if len(S)!=len(E[k]):E[k]&=S;new=True
            if not new:break
        q=min((len(V),k) for k,V in E.items())[0]
        if max(map(len,E.values()))>1:
            _,k=min((len(V),k) for k,V in E.items() if len(V)>1)
            for x in sorted(E[k]):
                U={i:(set(v) if i!=k else {x}) for i,v in E.items()};visit(U)
            return
        stats['support automorphisms']+=1
        G=[P0[next(iter(E[k]))] for k in range(9)];B={}
        def target(p,t):return p+tuple(G[3*j+h][t[j]] for j,h in enumerate(p))
        def mask(p,t):return sum(1<<(4*(3*j+h)+t[j]) for j,h in enumerate(p))
        for p,R in A.items():
            for t,w in R:
                v=C[target(p,t)];q=mask(p,t)+(int(w!=v)<<36)
                while q&((1<<36)-1):
                    i=(q&-q).bit_length()-1
                    if i not in B:B[i]=q;break
                    q^=B[i]
                else:
                    if q:return
        stats['sign-feasible']+=1
        x=0
        for i,k in sorted(B.items(),reverse=True):
            if ((k&x).bit_count()+int(k>>36))%2:x|=1<<i
        shifts=[]
        for p,R in D0.items():
            Z=defaultdict(F)
            for t,w in R:
                Z[target(p,t)]+=(-1 if (x&mask(p,t)).bit_count()%2 else 1)*w
                Z[p+t]-=w
            shifts.extend((p,str(w)) for p,w in Z.items() if w)
        if shifts:
            stats['nonzero_diagonal_shifts']+=1
            if len(witness)<16:witness.append(dict(permutations=G,sign_bits=x,changes=shifts))
    visit(dom)
    print(dict(stats),'seconds',round(perf_counter()-t0,1),flush=True)
    (HERE/'abstract-triangle-offdiag-color-monomial-transfer.json').write_text(json.dumps(dict(stats=stats,examples=witness),indent=2))
if __name__=='__main__':run()
