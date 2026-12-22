#!/usr/bin/env python3
import json
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import numpy as np
from scout_C1196_trace_mask_borel_module_envelopes import envelopes,nullR,dims,check,W
from verify_C1160_octonion_local_compression import rat_rref

pairs=[(0,1),(0,2),(1,2)]
def footprint(M,i,j):
 k=3-i-j;D={}
 for a,b in product(range(dims[i]),range(dims[j])):
    w=tuple(x+y for x,y in zip(W[i][a],W[j][b]));D.setdefault(w,[]).append((a,b))
 out={};
 for w,S in D.items():
    z=[]
    for X in M:
        for c in range(dims[k]):
            v=[]
            for a,b in S:
                x=[0]*3;x[i]=a;x[j]=b;x[k]=c;v.append(X[tuple(x)])
            z.append(v)
    rr=len(rat_rref(z)[1]);out[w]=rr
 return out

def nullM(L):
 P=list(product(*[range(x) for x in dims]));z=[np.array([a[i*dims[1]+j]*int(k==v) for i,j,k in P],dtype=object).reshape(dims) for a,v in product(L[0],range(dims[2]))];
 MM=[]
 for loop,(i,j) in enumerate(pairs[1:],1):
    k=3-i-j;F=nullR(L[loop],dims[i]*dims[j]);
    for f,v in product(F,range(dims[k])):
        m=[]
        for X in z:
            y=[0]*3;y[k]=v;w=Q(0)
            for a,b in product(range(dims[i]),range(dims[j])):
                vv=f[a*dims[j]+b];
                if vv:y[i]=a;y[j]=b;w+=vv*X[tuple(y)]
            m.append(w)
        MM.append(m)
 B=nullR(MM,len(z));return [sum(y*x for y,x in zip(u,z)) for u in B]

def check_case(C,M,L):
 assert len(M)>=8
 dif=[]
 for ix,(i,j) in enumerate(pairs):
    D=footprint(M,i,j);S=footprint([np.zeros(dims,dtype=object)],i,j);native=footprint(native_tensor(),i,j);
    slots=dict(zip(L[ix]['weight_order'],L[ix]['allocation']));
    for w,x in D.items():
        f=native[w]+slots.get(w,0)
        if x>f:dif.append(dict(pair=[i,j],weight=w,footprint=x,max=f))
 return dif

def native_tensor():
 from scout_C1196_trace_mask_borel_module_envelopes import T
 X=np.zeros(dims,dtype=object)
 for i,j,k,w in T:X[i,j,k]+=w
 return [X]

if __name__=='__main__':
 check();L=[envelopes(*q)[0] for q in pairs];cases=json.loads(Path('C-FMM-1197-WIDTH3-TRACE-MASK-JOINT-PAIRSPACE.json').read_text())['residual'];
 out=[]
 for C in cases:
    U=[L[i][C[k]] for i,k in enumerate('ijk')];M=nullM([j['base'] for j in U]);df=check_case(C,M,U)
    print(C,'exact enlarged dimension',len(M),'offending',df,flush=True)
    out.append(dict(case=C,dim=len(M),diff=df,base=[list(map(str,k.reshape(-1))) for k in M]))
 Path('C-FMM-1198-WIDTH3-TRACE-MASK-FOOTPRINTS.json').write_text(json.dumps(out,indent=2)+'\n')
