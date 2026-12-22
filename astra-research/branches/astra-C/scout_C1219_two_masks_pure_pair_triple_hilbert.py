#!/usr/bin/env python3
"""Force shared pure apolar spaces from exact pair and triple prolongations."""
from itertools import product
from pathlib import Path
import json
from scout_C1218_two_masks_full_borel import Full,C
from scout_C1215_two_masks_triple_prolongation import P,prolong,coordinates

def foot(F,D,dd,space,q):
    assert all(a<=b for a,b in zip(q,dd))
    nd=tuple(b-a for a,b in zip(q,dd)); coords=coordinates(D,q); dc=coordinates(D,nd)
    ix={z:i for i,z in enumerate(coordinates(D,dd))}
    def plus(u,v):
        return tuple(tuple(sorted(a+b)) for a,b in zip(u,v))
    indices=[[ix[plus(p,w)] for p in coords] for w in dc]
    return F.red([[v[j] for j in rr] for v in space for rr in indices])[0]

def intersection(F,Z,B):
    B,ps=F.red(B);n=len(B[0]);f=set(ps)
    Q=[[v[j]-sum(v[p]*b[j] for p,b in zip(ps,B)) for v in Z] for j in range(n) if j not in f]
    K=F.null(Q,len(Z))
    return [[sum(a*b for a,b in zip(x,v)) for v in zip(*Z)] for x in K]

def close(M,S,depth=4):
    F=M.F; D=M.dims; r=M.r; total={}; fixed=dict(S); hi={}
    def allowed(k):
        q=tuple(int(a>0) for a in k)
        return min(r,len(coordinates(D,k)))
    def dmsg(k,cap,n):
        return ('under_hilbert',k,cap,n)
    for k in sorted([q for q in product(range(depth+1),repeat=3) if 1<=sum(q)<=depth],key=lambda q:(sum(q),q)):
        needed=allowed(k); f=tuple(int(a>0) for a in k)
        if k not in S:
            candidates=[]
            for j,h in enumerate(k):
                if not h:continue
                q=list(k);q[j]-=1;q=tuple(q)
                if q in hi and hi[q] is not None:
                    B=prolong(F,D,q,j,hi[q]);candidates.append(B)
                    if len(B)<needed:return dmsg(k,len(B),needed),total,fixed
            if candidates:
                Z=None
                for B in candidates:
                    if Z is None:Z=B;continue
                    Z=intersection(F,Z,B)
                    if len(Z)<needed:return dmsg(k,len(Z),needed),total,fixed
                hi[k]=Z
            else:
                N=len(coordinates(D,k))
                hi[k]=[[int(i==j) for i in range(N)] for j in range(N)] if N==needed else None
        else:
            assert len(S[k])==needed
            hi[k]=S[k]
        total[k]=len(hi[k]) if hi[k] is not None else len(coordinates(D,k))
    for turn in range(10):
        changed=False
        for k,B in hi.items():
            if B is None:continue
            if len(B)!=allowed(k) and k not in fixed:continue
            if k not in fixed:fixed[k]=B; changed=True
            for q in hi:
                if q==k or any(a>b for a,b in zip(q,k)):continue
                if len(fixed.get(q,[]))==allowed(q):
                    # Still explicitly check that all forced contractions fall inside the exact space.
                    pass
                H=foot(F,D,k,fixed[k],q)
                E=F.red(fixed.get(q,[])+H)[0]
                if len(E)>allowed(q):return ('forced_footprint',q,len(E),k),total,fixed
                if len(E)>len(fixed.get(q,[])):fixed[q]=E;changed=True
        if not changed:break
    return None,total,fixed

if __name__=='__main__':
    M=Full(C.Field(0)); L=[M.envelopes(*q)[0] for q in C.PAIRS]
    known=json.loads(Path('C-FMM-1218-WIDTH4-BOTH-FULL-BOREL-R10-CHAR0.json').read_text())['surviving']
    out=[]
    for z in known:
        U,Y=P.exactE(M,L,z);pre=P.cap_from_footprints(M,U,Y)
        Q=[(u,v) for u,v in enumerate(C.PAIRS)]
        E={tuple(int(k in s) for k in range(3)):U[i]['basis'] for i,s in Q}
        assert all(len(e)==10 for e in E.values())
        for al in P.allocs(Y,P.baseline_caps(M,U,Y,pre),10):
            fail,G,free=P.contact(M,U,Y,al,pre)
            if fail:continue
            if free:
                out.append(dict(case=[z[i] for i in 'ijk'],free=free))
                print([z[i] for i in 'ijk'],'FREE',free,flush=True)
                continue
            X=[v for V in G.values() for v in V]
            assert len(X)==10
            r,t,fix=close(M,{**E,(1,1,1):X},3)
            out.append(dict(case=[z[i] for i in 'ijk'],fail=r,upper=[(k,v) for k,v in t.items()],required=[(k,len(v)) for k,v in fix.items()]))
            print([z[i] for i in 'ijk'],r, 'required',[(k,len(v)) for k,v in fix.items() if sum(k)>1],flush=True)
    Path('C-FMM-1219-WIDTH4-FULL-BOREL-PURE-PAIR-TRIPLE-R10.json').write_text(json.dumps(out,indent=2)+'\n')
