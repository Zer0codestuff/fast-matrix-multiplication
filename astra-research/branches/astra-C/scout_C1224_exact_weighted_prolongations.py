#!/usr/bin/env python3
"""Fast, exact divided-power prolongations split by torus characters."""
from collections import defaultdict
from functools import lru_cache
import argparse,json
from pathlib import Path
from scout_C1218_two_masks_full_borel import Full,C
import scout_C1215_two_masks_triple_prolongation as S
import scout_C1219_two_masks_pure_pair_triple_hilbert as H
from scout_C1222_two_masks_higher_hilbert_incidence_tangent import ntangent

def backend(M):
    F=M.F; D=M.dims;W=M.W;N=M.N
    def add(a,b):return tuple(x+y for x,y in zip(a,b))
    @lru_cache(maxsize=None)
    def basis(dd):
        q=S.coordinates(D,dd);w=[tuple(sum(W[m][j][h] for m,s in enumerate(v) for j in s) for h in range(N)) for v in q]
        return q,w,{p:k for k,p in enumerate(q)}
    def prolong(F0,D0,dd,m,space):
        old,w0,lookup=basis(tuple(dd));n=D[m];d=len(space)
        rr=defaultdict(list)
        for i,v in enumerate(space):
            a={w0[j] for j,u in enumerate(v) if u};assert len(a)==1;rr[a.pop()].append(i)
        def addrow(cons,wt,u,v):
            uu=dict(u); uv=dict(v)
            a={i:vv for i,vv in uu.items() if vv}
            for i,b in uv.items():
                a[i]=F.r(a.get(i,0)-b)
                if not a[i]:del a[i]
            if a:cons[wt].append(a)
        vn=[[(i,u) for i,u in enumerate(v) if u] for v in zip(*space)]
        if not d:return []
        cons=defaultdict(list);buckets=defaultdict(list)
        for w,indices in rr.items():
            for j in range(n):
                b=add(w,W[m][j]);buckets[b]+=[j*d+i for i in indices]
        for k,q in enumerate(old):
            for i in set(q[m]):
                for j in range(i+1,n):
                    w=add(w0[k],W[m][j]);q2=list(q);z=list(q[m]);z.remove(i);z.append(j);q2[m]=tuple(sorted(z))
                    g=lookup[tuple(q2)]
                    addrow(cons,w,[(j*d+c,v) for c,v in vn[k]],[(i*d+c,v) for c,v in vn[g]])
        nd=list(dd);nd[m]+=1;new,ww,_=basis(tuple(nd));out=[]
        coord=defaultdict(list)
        for h,q in enumerate(new):
            j=q[m][-1];w=list(q);w[m]=q[m][:-1]
            k=lookup[tuple(w)];coord[ww[h]].append((h,j,k))
        for w,I in buckets.items():
            R=F.null([[a.get(i,0) for i in I] for a in cons[w]],len(I))
            for u in R:
                c=dict(zip(I,u));v=[0]*len(new)
                for h,j,k in coord[w]:v[h]=F.r(sum(c.get(j*d+i,0)*b for i,b in vn[k]))
                assert any(v)
                out.append(v)
        return out
    def it(F0,Z,B):
        PP=B+Z
        n=len(B[0])
        # Homogeneity allows block splits based on literal shared index supports.
        from collections import defaultdict
        R=defaultdict(list)
        b0={}
        # Space B need not partition into disjoint supports together with Z; union overlap connects.
        parent=list(range(n))
        def root(i):
            while parent[i]!=i:
                parent[i]=parent[parent[i]];i=parent[i]
            return i
        for v in PP:
            r=[i for i,x in enumerate(v) if x]
            if not r:continue
            f=root(r[0])
            for i in r[1:]:parent[root(i)]=f
        for i in range(n):R[root(i)].append(i)
        M1=defaultdict(list);M2=defaultdict(list)
        for S in (Z,B):
            H=M1 if S is Z else M2
            for v in S:
                addr=root(next(i for i,x in enumerate(v) if x));H[addr].append([v[j] for j in R[addr]])
        ans=[]
        for a,L in R.items():
            if not M1[a] or not M2[a]:continue
            Q=F.null(F.null(M1[a],len(L))+F.null(M2[a],len(L)),len(L))
            for w in Q:
                y=[0]*n
                for j,v in zip(L,w):y[j]=v
                ans.append(y)
        return ans
    return prolong,it

if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--depth',type=int,default=5);a=A.parse_args()
    M=Full(C.Field(0));L=[M.envelopes(*q)[0] for q in C.PAIRS]
    known=json.loads(Path('C-FMM-1218-WIDTH4-BOTH-FULL-BOREL-R10-CHAR0.json').read_text())['surviving']
    fresh=json.loads(Path('C-FMM-1222-WIDTH4-UNFROZEN-HIGHER-INCIDENCE-TANGENT.json').read_text()); good={tuple(r['case']) for r in fresh if r.get('tangent',0)>=150}
    old=S.prolong;S.prolong,H.intersection=backend(M);out=[]
    for z in known:
        key=tuple(z[k] for k in 'ijk')
        if key not in good:continue
        U,Y=S.P.exactE(M,L,z);pre=S.P.cap_from_footprints(M,U,Y)
        E={tuple(int(k in s) for k in range(3)):U[i]['basis'] for i,s in enumerate(C.PAIRS)}
        for al in S.P.allocs(Y,S.P.baseline_caps(M,U,Y,pre),10):
            fail,G,free=S.P.contact(M,U,Y,al,pre)
            if fail or free:continue
            X=[v for V in G.values() for v in V];assert len(X)==10
            for q,v in E.items():
                for m,d in enumerate(q):
                    if not d:continue
                    Z0=old(M.F,M.dims,q,m,v);Z1=S.prolong(M.F,M.dims,q,m,v)
                    assert len(Z0)==len(Z1)==len(M.F.red(Z0+Z1)[0])
            r,t,fix=H.close(M,{**E,(1,1,1):X},a.depth)
            if r:
                out.append(dict(case=key,early=r));print(key,'IMPOSSIBLE',r,flush=True);continue
            frozen={k:v for k,v in fix.items() if len(v)==min(10,len(S.coordinates(M.dims,k)))}
            print(key,'DIM-CHECK',list(frozen),flush=True)
            d,c=ntangent(M,frozen)
            out.append(dict(case=key,nodes=[(k,len(v)) for k,v in frozen.items()],tangent=d,blocks=c));print(key,'DIM',d,flush=True)
    Path(f'C-FMM-1224-WIDTH4-UNFROZEN-INCIDENCE-DEPTH{a.depth}.json').write_text(json.dumps(out,indent=2)+'\n')
