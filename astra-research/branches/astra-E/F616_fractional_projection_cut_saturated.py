#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import json
import numpy as np
def packing(A,v,w):
    m,n=A.shape
    B=np.empty((m+1,n+m+1))
    B[:m,:n]=A;B[:m,n:n+m]=np.eye(m);B[:m,-1]=v
    B[m,:n]=-np.asarray(w);B[m,n:]=0
    basis=list(range(n,n+m))
    for it in range(10000):
        js=np.where(B[m,:-1]<-1e-10)[0]
        if len(js)==0:
            ans=np.zeros(n)
            for i,j in enumerate(basis):
                if j<n:ans[j]=B[i,-1]
            return ans,B[m,-1]
        j=js[0];ids=np.where(B[:m,j]>1e-10)[0]
        assert len(ids)
        ra=B[ids,-1]/B[ids,j];mini=ra.min()
        i=min((i for k,i in enumerate(ids) if abs(ra[k]-mini)<1e-10),key=lambda z:basis[z])
        B[i]/=B[i,j]
        g=B[:,j].copy();g[i]=0
        B-=g[:,None]*B[i,None,:]
        basis[i]=j
    raise RuntimeError('No LP convergence')
p=Path(__file__).parent
Wt={tuple(int(k,16) for k in f'{int(i):03x}'):(int(a),int(b)) for i,a,b in
   [x.split() for x in (p/'F605_LOOKAHEAD_WEIGHTS_INTEGER.tsv').read_text().splitlines()[1:]]}
coords=[(2*i+k,2*k+j,2*j+i) for i,k,j in product(range(2),repeat=3)]
marker=(0,2,3)
def reach(h,qs=7):
 x,y,z=[h>>t&1 for t in (2,1,0)];c=(2*x+y,2*y+z,2*z+x)
 F=[]
 for g in range(3):
    Mark=marker[g];P=15^((qs>>(2-g)&1)<<Mark);cp=c[g]
    f=[]
    for a in range(4):f.append(sum(1<<j for j in range(4) if (P>>(a^(cp&j))&1) and not (a^(cp&j)==j==Mark)))
    row={}
    for M in range(1,16):
        ans=0
        for a in range(4):
            if M>>a&1:ans|=f[a]
        row[ans]=row.get(ans,0)|M
    F.append((f,row))
 ghost={a for a in product(range(4),repeat=3) if not any(all(F[g][0][a[g]]>>s[g]&1 for g in range(3)) for s in coords)}
 return F,ghost
def kat(r,xy):
 S=[a for a in coords if all(u>>i&1 for i,u in zip(a,r))]
 if not S:return 0
 if len(S)==8:return 7
 if len(S)==6:return 6
 b=max(len({a[g] for a in S}) for g in range(3))
 if len(S)==5:
    # Each five-monomial product projection deletes one compatible coordinate pair.
    assert sorted(u.bit_count() for u in r)==[3,3,4],r
    return 5
 if len(S)==4 and b==3:
    # If square 3x3 matrix-slice span: seek nonzero square monomial coefficient
    # in a 2x2 minor, no other contributions in that minor. This excludes rank 3
    # provided there is a 3-dimensional slice space.
    for j in range(3):
        ks=[g for g in range(3) if g!=j]
        lookup={(a[ks[0]],a[ks[1]]):a[j] for a in S}
        assert len(lookup)==len(S)
        if len({a[j] for a in S})==3:
            for a,i in lookup.items():
                for b,k in lookup.items():
                    if i==k and a[0]!=b[0] and a[1]!=b[1] and                       ((a[0],b[1]) not in lookup or (b[0],a[1]) not in lookup):
                       return 4
    # Remaining examples with 4 monomials are either (3,3,3) all-singular with a
    # rank-one basis obstruction, or a small flattening. Do not rely on labels.
    return 3
 return b
def build(h,qs):
 F,gh=reach(h,qs)
 # Maximal generators of all physical supports yielding each priced successor.
 C=[]
 known=0
 for a in product(*(list(row.items()) for _,row in F)):
    P,M=zip(*a)
    live=any(all(P[g]>>z[g]&1 for g in range(3)) for z in coords)
    if live and P not in Wt:raise KeyError(h,P)
    if live:known+=1
    C.append((M,Wt[P] if live else (0,0)))
 # Any Cartesian top projection avoiding all ghosts has exactly its specified
 # projected matrix multiplication coefficient tensor for every candidate stencil.
 ell={}
 for m in product(range(1,16),repeat=3):
    if any(all(m[g]>>a[g]&1 for g in range(3)) for a in gh):continue
    z=kat(m,None)
    if z:ell[m]=z
 ell={m:k for m,k in ell.items() if not any(n!=m and q>=k and all((s&t)==s for s,t in zip(n,m)) for n,q in ell.items())}
 C.sort();M=sorted(ell)
 A=np.array([[int(all(x&y for x,y in zip(c,m))) for m in M] for c,w in C],dtype=np.int8)
 v=[a+b*11**.5 for c,(a,b) in C]
 x,opt=packing(A,v,[ell[m] for m in M])
 basic=[[m,ell[m],float(y)] for m,y in zip(M,x) if y>1e-8]
 return dict(price=float(opt),projections=len(M),known=known,rows=len(C),ghost=len(gh),basic=basic,weight_rows=C)
if __name__=="__main__":
 out={}
 for q,h in product((7,1,3),range(8)):
   ans=build(h,q)
   out[f'{q}:{h}']=ans
   print(q,h,*[ans[k] for k in ('price','projections','known','rows','ghost')],flush=True)
 (p/'F616_FRACTIONAL_PROJECTION_CUT_SCREEN.json').write_text(json.dumps(out,indent=1)+'\n')
