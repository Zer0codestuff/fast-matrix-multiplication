#!/usr/bin/env python3
"""Unfrozen incidence tangent with all forced larger multidegrees."""
from itertools import product
from collections import defaultdict
from pathlib import Path
import json
import numpy as np
from scout_C1218_two_masks_full_borel import Full,C
from scout_C1215_two_masks_triple_prolongation import P,coordinates
from scout_C1219_two_masks_pure_pair_triple_hilbert import close,foot
from scout_C1220_two_mask_pair_triple_secant_incidence_tangent import weight,sub,plus

def ntangent(M,spaces,p=1009):
    F=M.F; D=M.dims;W=M.W;off=0;walls={};places={};rows=defaultdict(list); V={}
    def wcoord(v):return tuple(sum(W[m][j][h] for m,s in enumerate(v) for j in s) for h in range(M.N))
    for k,S in spaces.items():
        P=coordinates(D,k); WW=[wcoord(q) for q in P]; X,xp=F.red(S)
        free=sorted(set(range(len(P)))-set(xp)); wX=[weight(WW,v) for v in X];Q={}
        for i in range(len(X)):
            for h in free:Q[i,h]=off;V[off]=sub(WW[h],wX[i]);off+=1
        walls[k]=Q; places[k]=P,X,xp,free
    for o in places:
        HH,Z,zp,zfree=places[o];zix={q:j for j,q in enumerate(HH)};zfset=set(zfree);zvars=walls[o]
        for k in places:
            if k==o or any(a>b for a,b in zip(k,o)):continue
            add=tuple(b-a for a,b in zip(k,o));P2,X,xp,free=places[k];Q=walls[k]
            for c in coordinates(D,add):
                idx=[]
                for b in P2:
                    v=tuple(tuple(sorted(x+y)) for x,y in zip(b,c));idx.append(zix[v])
                for b in range(len(Z)):
                    assert all(not sumprog for sumprog in 
                        [Z[b][idx[h]]-sum(Z[b][idx[j]]*X[i][h] for i,j in enumerate(xp)) for h in free])
                    for h in free:
                        row={}
                        if idx[h] in zfset:row[zvars[b,idx[h]]]=1
                        for i,j in enumerate(xp):
                            v=X[i][h]
                            if v and idx[j] in zfset:row[zvars[b,idx[j]]]=-v
                            u=Z[b][idx[j]]
                            if u:row[Q[i,h]]=-u
                        if row:
                            w={V[i] for i in row};assert len(w)==1
                            rows[next(iter(w))].append(row)
    bins=defaultdict(list)
    for x,w in V.items():bins[w].append(x)
    cnt=[]
    for w,B in bins.items():
        R=np.array([[C.mod(r.get(j,0),p) for j in B] for r in rows[w]],dtype=np.int64).reshape(-1,len(B))
        k=C.rank_mod(R,p);cnt.append((w,len(B),len(rows[w]),k))
    return off-sum(x[-1] for x in cnt),cnt

if __name__=='__main__':
    M=Full(C.Field(0)); L=[M.envelopes(*q)[0] for q in C.PAIRS]
    known=json.loads(Path('C-FMM-1218-WIDTH4-BOTH-FULL-BOREL-R10-CHAR0.json').read_text())['surviving']
    out=[]
    for z in known:
        U,Y=P.exactE(M,L,z);pre=P.cap_from_footprints(M,U,Y)
        E={tuple(int(k in s) for k in range(3)):U[i]['basis'] for i,s in enumerate(C.PAIRS)}
        assert all(len(e)==10 for e in E.values())
        for al in P.allocs(Y,P.baseline_caps(M,U,Y,pre),10):
            fail,G,free=P.contact(M,U,Y,al,pre)
            if fail:continue
            key=[z[i] for i in 'ijk']
            if free:
                out.append(dict(case=key,free=free));print(key,'FREE',free,flush=True)
                continue
            X=[v for V in G.values() for v in V];assert len(X)==10
            r,t,fix=close(M,{**E,(1,1,1):X},3)
            if r:
                out.append(dict(case=key,early=r));print(key,'IMPOSSIBLE',r,flush=True)
                continue
            frozen={k:v for k,v in fix.items() if len(v)==min(10,len(coordinates(M.dims,k)))}
            d,c=ntangent(M,frozen)
            out.append(dict(case=key,nodes=[(k,len(v)) for k,v in frozen.items()],tangent=d,blocks=c))
            print(key,'DIM',d,flush=True)
    Path('C-FMM-1222-WIDTH4-UNFROZEN-HIGHER-INCIDENCE-TANGENT.json').write_text(json.dumps(out,indent=2)+'\n')
