#!/usr/bin/env python3
"""C1215 exact low-degree prolongation plus forced apolar footprints, matched C1212."""
from itertools import product
from pathlib import Path
import json
import scout_C1215_two_masks_triple_prolongation as S
import scout_C1210_two_ranktwo_mask_exact_flag_refinement as P
from verify_C1200_trace_mask_border9_standalone import Field,PAIRS

def foot(F,D,dd,space,drop):
    PC=S.coordinates(D,dd);n=D[drop];md=dd[drop];remain=[i for i in range(3) if i!=drop]
    coords=list(dict.fromkeys(tuple(z[i] for i in remain) for z in PC))
    delta=list(dict.fromkeys(z[drop] for z in PC))
    idx={z:i for i,z in enumerate(PC)}
    def t(p,q):
        r=list(q);r.insert(drop,p);return tuple(r)
    rr=[[u[idx[t(p,q)]] for q in coords] for u in space for p in delta]
    return F.red(rr)[0]

def contract(F,D,dd,space,drop,linear):
    PC=S.coordinates(D,dd);n=D[drop]
    td=list(dd);td[drop]-=1
    idx={z:i for i,z in enumerate(PC)}
    def up(p,j):
        q=list(p);q[drop]=tuple(sorted(q[drop]+(j,)));return tuple(q)
    rr=[[sum(l*r[idx[up(q,j)]] for j,l in enumerate(linear)) for q in S.coordinates(D,td)] for r in space]
    return F.red(rr)[0]

def bounded(M,space,r,depth=2):
    F=M.F; D=M.dims; EA={(1,1,1):space}; pairS={}; control=[]
    for l in range(depth+1):
        for d in product(range(l+1),repeat=3):
            if sum(d)!=l:continue
            k=tuple(1+v for v in d)
            if l:
                m=next(j for j,u in enumerate(d) if u);e=list(k);e[m]-=1;e=tuple(e)
                T=S.prolong(F,D,e,m,EA[e]);EA[k]=T
            else:T=space
            if len(T)<r:return ('prolongation',k,len(T)),control
            if len(T)>r:continue
            for m in range(3):
                if k[m]!=1:continue
                q=list(k);q[m]=0;q=tuple(q)
                R=F.red(pairS.get(q,[])+foot(F,D,k,T,m))[0];pairS[q]=R
                if len(R)>r:return ('forced_footprint',q,len(R)),control
            angles=[]
            if l==1:
                m=d.index(1)
                for c in [tuple(1 for _ in range(D[m])),tuple(1+i for i in range(D[m])),tuple((i+1)**2 for i in range(D[m]))]:
                    angles.append(len(contract(F,D,k,T,m,c)))
            control.append((k,len(T),angles,[(q,len(R)) for q,R in pairS.items()]))
    return None,control

if __name__=='__main__':
    M=P.ModelTwo(Field(0),4,10); Ls=[M.envelopes(*q)[0] for q in PAIRS]
    known=json.loads(Path('C-FMM-1210-WIDTH4-BOTH-R10-EXACT-FLAG-REFINEMENT.json').read_text())['survivors']
    cap={tuple(z[k] for k in 'ijk') for z in json.loads(Path('C-FMM-1212-WIDTH4-BOTH-R10-PAIR-APOLAR-HILBERT.json').read_text())['surviving']}
    out=[]
    for i,item in enumerate(known):
        z=item['case']; key=tuple(z[k] for k in 'ijk')
        if key not in cap:continue
        U,Y=P.exactE(M,Ls,z);pre=P.cap_from_footprints(M,U,Y)
        lookup={tuple(w):h for w,h in item['actual']}; al={w:lookup.get(w,0) for w in Y}
        fail,G,free=P.contact(M,U,Y,al,pre);assert not fail and not free
        full=[v for V in G.values() for v in V]
        result,details=bounded(M,full,10);out.append(dict(case=i,key=key,fail=result,H=details,tape=[[str(x) for x in v] for v in full]))
        print(i,key,result,[(k,d,a) for k,d,a,_ in details],flush=True)
    Path('C-FMM-1216-WIDTH4-BOTH-R10-FORCED-FOOTPRINTS.json').write_text(json.dumps(out,indent=2)+'\n')
