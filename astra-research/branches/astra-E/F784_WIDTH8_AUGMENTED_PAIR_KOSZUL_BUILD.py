#!/usr/bin/env python3
"""Build full 4×24×24 tensor of limit composition from exact Borel pair profiles."""
from pathlib import Path
src=Path('../astra-C/fmm_C984_full22_apolar_pair.py').read_text()
ctx={};exec(src[:src.index('for p in (2,3,5,101):')],ctx)
from itertools import product
import sys
n=8
def pars(p):
 out=[]
 for P in ctx['partitions'](n,p):
    if any(c!=(0,0) for c in P[3:]):continue
    k1=ctx['kernel'](P,p,0)
    if k1<24:continue
    k2=ctx['kernel'](P,p,1)
    if k2<24:continue
    out.append(P)
 return out
def make(P,Q):
 Q=Q[::-1] # physical left and right occupied widths disjoint.
 R=[];S=[];cs=0;cr=0;coefs=[]
 for w,(l,r) in enumerate(zip(P,Q)):
    m=2+ctx['cost'](l);n=2+ctx['cost'](r)
    assert min(m,n)==2
    R.append(n);S.append(m)
    if m>=n:
     for j,term in enumerate(ctx['basis']([l])):
      for a,c in term:
       coefs.append((2*(a%2)+a//2,cs+j,cr+c))
    else:
     for j,term in enumerate(ctx['basis']([r])):
      for a,b in term:
       coefs.append((a,cs+b,cr+j))
    cs+=m;cr+=n
 return R,S,coefs
if __name__=='__main__':
 p=int(sys.argv[1]);out=pars(p);N=len(out)
 print(N*N)
 for i,j in product(range(N),repeat=2):
    R,S,T=make(out[i],out[j])
    print(i,j,*R,*S,len(T))
    for a,b,c in T:print(a,b,c)
 print('profiles',p,*out,file=sys.stderr)
