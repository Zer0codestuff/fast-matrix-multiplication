#!/usr/bin/env python3
import json,math
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import numpy as np
from scout_C1196_trace_mask_borel_module_envelopes import envelopes,nullR,dims,check
from scout_C1175_octonion_mixed_packet_atlas import rank,P

def mod(a):
 a=Q(a);return (a.numerator*pow(a.denominator,-1,P))%P

def tri(AB):
 return np.array([[AB[r][i*dims[1]+j] * int(k==z) for i,j,k in product(*[range(x) for x in dims])] for r,z in product(range(len(AB)),range(dims[2]))],dtype=np.int64)

def cons(A,m,n):
 s=3-m-n;F=nullR(A,dims[m]*dims[n]);return np.array([[mod(f[p[m]*dims[n]+p[n]])*int(p[s]==v) for p in product(*[range(x) for x in dims])] for f,v in product(F,range(dims[s]))],dtype=np.int64)

if __name__=='__main__':
 check();L01,_=envelopes(0,1);L02,_=envelopes(0,2);L12,_=envelopes(1,2)
 cs02=[cons(z['base'],0,2) for z in L02];cs12=[cons(z['base'],1,2) for z in L12];out=[];rates=[]
 for i,A in enumerate(L01):
    z=tri([[mod(v) for v in x] for x in A['base']]);U=[C@z.T%P for C in cs02];V=[C@z.T%P for C in cs12];rr=[]
    for j,k in product(range(len(U)),range(len(V))):
        d=len(z)-rank(np.concatenate((U[j],V[k]),axis=0));rr.append(d)
        if d>=8:out.append(dict(i=i,j=j,k=k,dim=d,exact=[A['exact'],L02[j]['exact'],L12[k]['exact']]))
    rates.append(dict(i=i,max=max(rr),possible=sum(d>=8 for d in rr)));print(rates[-1],flush=True)
 Path('C-FMM-1197-WIDTH3-TRACE-MASK-JOINT-PAIRSPACE.json').write_text(json.dumps(dict(rates=rates,residual=out),indent=2)+'\n')
