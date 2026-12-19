"""Optimize adaptive Strassen masks over exact independent primal-dual gauges."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,sys,time
import numpy as np
from E45_adaptive_outer_scan import D,base,p
def run(N):
 t0=time.perf_counter();J=json.load(open(p/f'E45-adaptive-outer-cap{N}.json'));base(N)
 for v in J['all']:D.A.put('E45-first-adaptive-stage',v['shape'],v['adaptive'])
 A=D.run();M=json.load(open(p/'E47-strassen-gauge-masks.json'));Q=[];groups=[]
 for par in product((0,1),repeat=3):
    o=[V if b else [[127,None]] for b,V in zip(par,M)];H={}
    for ((a,P),(b,Q0),(c,R)) in product(*o):
        k=0
        K=Counter((0 if a>>j&1 else 1)+(0 if b>>j&1 else 2)+(0 if c>>j&1 else 4) for j in range(7));T=tuple(K[j] for j in range(8))
        H.setdefault(T,(a,b,c,P,Q0,R))
    shp=[h for h in A if min(h)>=2 and tuple(a%2 for a in h)==par];W=[]
    for h in shp:
        q=[a//2 for a in h];W.append([A[tuple(sorted(q[i]+(int(z>>i&1) if par[i] else 0) for i in range(3)))] for z in range(8)])
    L=list(H);T0=np.array(W,dtype=np.int64)@np.array(L,dtype=np.int64).T
    for i,ls in enumerate(shp):
        k=int(np.argmin(T0[i]));v=int(T0[i,k]);b=A[ls]
        if v<b:
            a,c,d,*pw=H[L[k]]
            K=tuple(sorted((tuple(sorted(q//2+((t>>i)&1)*par[i] for i,q in enumerate(ls))),L[k][t]) for t in range(8) if L[k][t]))
            assert sum(A[h]*cnt for h,cnt in K)==v
            Q.append(dict(shape=ls,prior=b,adaptive=v,savings=b-v,masks=(a,c,d),gauge=pw,leaves=[(h,cnt,A[h]) for h,cnt in K]))
    groups.append(dict(parity=par,mask_patterns=len(H),shapes=len(shp)))
 Q.sort(key=lambda t:(-t['savings'],t['shape']))
 for v in Q:D.A.put('E47-gauged-Strassen-outer',v['shape'],v['adaptive'])
 B=D.run() if Q else A;U=sorted(((a-B[h],h,a,B[h]) for h,a in A.items()if a>B[h]),reverse=True)
 out=dict(cap=N,groups=groups,direct=len(Q),after_closure=len(U),all=Q,propagated=U,elapsed=time.perf_counter()-t0)
 (p/f'E47-adaptive-Strassen-gauge-closure-cap{N}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items()if k not in ('all','propagated')},flush=True);print('top',Q[:4],U[:4],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
