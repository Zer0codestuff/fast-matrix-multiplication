#!/usr/bin/env python3
import json
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import numpy as np
from scout_C1196_trace_mask_borel_module_envelopes import envelopes,check,act,dims,W,nullR
from scout_C1198_trace_mask_borel_refine_footprints import footprint,native_tensor,pairs
from verify_C1160_octonion_local_compression import rat_rref

def monweight(q):return tuple(sum(W[i][q[i]][j] for i in range(3)) for j in range(5))
def raising(X,g):
 y=np.zeros_like(X)
 for q in product(*[range(n) for n in dims]):
    if not X[q]:continue
    for a in range(3):
        for k,c in act(a,g,q[a]).items():
            v=list(q);v[a]=k;y[tuple(v)]+=c*X[q]
 return y

def mm(v):return [Q(x) for x in v]

if __name__=='__main__':
 check();L=[envelopes(*q)[0] for q in pairs];cases=json.loads(Path('C-FMM-1198-WIDTH3-TRACE-MASK-FOOTPRINTS.json').read_text());nr=next(z for z in cases if z['dim']==9);Qq=nr['case'];U=[L[i][Qq[k]] for i,k in enumerate('ijk')];M=[np.array(mm(x),dtype=object).reshape(dims) for x in nr['base']]
 H={};
 for X in M:
    ww={monweight(q) for q in product(*[range(n) for n in dims]) if X[q]};assert len(ww)==1;H.setdefault(ww.pop(),[]).append(X)
 assert all(len(ww)==len(set(ww)) for ww in W) # determines a unique third coordinate if present
 records=[]
 for tau,part in H.items():
    D=len(part);other=[a for w,z in H.items() if w!=tau for a in z]
    R=[];ex=[]
    PP=[X for X in native_tensor()]+[raising(X,g) for X,g in product(M,range(2))]
    ix=[q for q in product(*[range(n) for n in dims]) if monweight(q)==tau];E=[list(z[u] for z in part) for u in ix];allrows=[]
    for X in PP:
        y=[X[u] for u in ix];
        if not any(y):continue
        red,ps=rat_rref([x+[v] for x,v in zip(E,y)]);assert ps==list(range(D));allrows.append([row[-1] for row in red[:D]])
    R+=allrows;native=footprint(native_tensor(),0,1)
    for ix,(i,j) in enumerate(pairs):
        k=3-i-j;F=footprint(native_tensor(),i,j);G=footprint(M,i,j);F0=footprint(other,i,j);slots=dict(zip(U[ix]['weight_order'],U[ix]['allocation']));
        for w in G:
            h=F[w]+slots.get(w,0)
            if G[w]<=h:continue
            if F0[w]>h or G[w]>h+1:
                ex.append(dict(pair=[i,j],weight=w,full=G[w],out=F0[w],allowed=h));continue
            cc=[v for v in range(dims[k]) if tuple(a+b for a,b in zip(w,W[k][v]))==tau];assert len(cc)==1, (tau,w,ix,G[w],F0[w]);cz=cc[0]
            ij=[(a,b) for a,b in product(range(dims[i]),range(dims[j])) if tuple(p+q for p,q in zip(W[i][a],W[j][b]))==w]
            def parse(X,cz):
                z=[0,0,0];z[k]=cz;Y=[]
                for a,b in ij:z[i]=a;z[j]=b;Y.append(X[tuple(z)])
                return Y
            O=[parse(X,c) for X,c in product(other,range(dims[k]))];Ann=nullR(O,len(ij));rows=[[sum(u*v for u,v in zip(f,parse(X,cz))) for X in part] for f in Ann]
            R+=nullR(rows,D)
    rr=len(rat_rref(R)[1]) if R else 0
    print('tau',tau,'dim',D,'forced annihilator rank',rr,'excluded unaffected',ex,flush=True)
    records.append(dict(removed_weight=tau,weight_dim=D,annihilator_rank=rr,unaffected_violations=ex))
 Path('C-FMM-1199-WIDTH3-TRACE-MASK-LAST-HYPERPLANE.json').write_text(json.dumps(dict(case=Qq,weights=records),indent=2)+'\n')
