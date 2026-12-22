#!/usr/bin/env python3
"""Stagewise apolar pair and (111)-through-third-pair relaxed census."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
import fmm_C986_full22_BC_roots as R
S=R.S
t=R.t
def components(edges):
    p=list(range(t))
    def f(i):
        while p[i]!=i:i=p[i]
        return i
    for i,j in edges:p[f(i)]=f(j)
    return [[i for i in range(t) if f(i)==j]for j in sorted({f(i) for i in range(t)})]
def pair_basis(rs,p):
    out=[]
    for c,m in enumerate(rs):
        u,v=divmod(c,2)
        out.extend([[(u*t+i,v*t+j)]for z,(i,j) in enumerate(R.roots)if m>>z&1])
        out.extend([[(u*t+i,v*t+i) for i in C]for C in components(R.dg(m,p)[1])])
    return out
def wedge_rank(terms,p,mode):
    cols=[]
    for T in terms:
        for i in range(2*t):
            d={}
            for u,v in T:
                z=(u,v)[mode]
                if z==i:continue
                a,b,s=S.wedge(i,z)
                key=((v,u)[mode],a,b)
                d[key]=d.get(key,0)+s
            cols.append(d)
    return len(cols)-S.rank(cols,p)
def offweights(AB,AC):
    masks={}
    for b,(w,z) in enumerate(R.roots):
        for C in R.D.allowed(AB[w],AC[t-1-z]):
            typ=sum(1<<l for l in {2*j+k for u,v,j,k in C})
            if typ not in masks:masks[typ]=[0]*9
            r=masks[typ].index(0) if not any((m>>b)&1 for m in masks[typ]) else 0
            a=masks[typ];r=0
            while a[r]>>b&1:r+=1
            a[r]|=1<<b
    return {i:[m for m in ms if m] for i,ms in masks.items()}
def meets_mask(rs):
    A=[(1<<len(R.roots))-1]*16
    for j in range(1,16):
        i=(j&-j).bit_length()-1
        A[j]=A[j-(j&-j)]&rs[i]
    return A
if __name__=="__main__":
 for p in (2,3,101):
    with redirect_stdout(StringIO()): pairs=R.D.test(p)
    rr=R.census(p); best=0; bx=None; hit=0;diag_relax=0; hist=Counter()
    # Relax diagonals to D_max, retain only root shapes still passing both BC constraints.
    pass_bc=[]
    for M in rr:
       pb=pair_basis(M,p)
       x=wedge_rank(pb,p,0)
       if x<18:hist['B-Fail']+=1;continue
       y=wedge_rank(pb,p,1)
       if y<18:hist['C-Fail']+=1;continue
       hist['BC-pass']+=1
       pass_bc.append((M,meets_mask(M),x,y))
    print("BC upper relaxation",p,dict(hist),flush=True)
    for AB,AC,N in pairs:
       off=offweights(AB,AC)
       diaphragm=sum(N[w][w] for w in range(t))
       for M,MAX,u,v in pass_bc:
          q=sum((MAX[typ]&a).bit_count() for typ,ls in off.items() for a in ls)
          if q+diaphragm<max(best,18):continue
          diag_relax+=1
          x,y=R.form_candidate(AB,AC,M,p)
          assert y==q
          if x>best:best=x;bx=(AB,AC,[[(i,j) for r,(i,j) in enumerate(R.roots) if m>>r&1] for m in M],y,u,v,sum(len(T) for T in [pair_basis(M,p)]))
          if x>=18:hit+=1
    print("p=%d best>cut17=%d passes=%d surveyed=%d witness=%s"%(p,best,hit,diag_relax,bx),flush=True)
