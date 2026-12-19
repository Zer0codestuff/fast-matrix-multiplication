"""Construct exact mixed Ballard two-generation GL2 family, and characterize contacts."""
from fmm_ballard_standard_cyclic_two_fixed import seed
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import sys,math,json,numpy as np,argparse,collections
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--radius',type=int,default=3)
P.add_argument('--extra-flips',type=int,default=1);P.add_argument('--depth',type=int,default=1)
a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
    for w in range(3):
        for v in uu:
            terms.append([v[(j-w)%3].tolist() for j in range(3)])
terms=np.asarray(terms,dtype=np.int64)
M=np.einsum('ia,ib,ic->abc',terms[:,0],terms[:,1],terms[:,2])
def rot(i,r):
 if i<2:return i
 if i<11:
   d,u=divmod(i-2,3);return 2+((d+r)%3)*3+u
 d,u=divmod(i-11,4);return 11+((d+r)%3)*4+u
def norm(x):
 g=math.gcd(*map(int,x));assert g
 return tuple(int(k)//(g if next(v for v in x if v)>0 else -g) for k in x)
def key(x):return tuple(tuple(norm(q) for q in t) for t in x)
def contacts(T):
    Z=[]
    for h in range(3):
      C=collections.defaultdict(list)
      for i,u in enumerate(T):C[norm(u[h])].append(i)
      for v in C.values():
        Z.extend((i,j,h) for i,j in combinations(v,2))
    return Z
def merge(T,i,j,m):
    r,s=[q for q in range(3) if q!=m]
    a,b=T[i].copy(),T[j].copy()
    # Degree and sign exact even after a chain of transformations.
    for q in (r,s):
        u=next(k for k in range(9) if a[q,k]);c=Fraction(int(b[q,u]),int(a[q,u]))
        assert all(Fraction(int(x))==c*int(y) for x,y in zip(b[q],a[q]))
        if q==r:f=c
        else:f*=c
    A=[list(map(int,q)) for q in a];A[m]=[int(x)+f*int(y) for x,y in zip(a[m],b[m])]
    return A
def flip(T,i,j,m,u,v):
    # T_i and T_j share a line on mode m; transfer exact proportionality to a different factor.
    a,b=T[i].copy(),T[j].copy();k=next(k for k in range(9) if a[m,k])
    f=Fraction(int(b[m,k]),int(a[m,k]));assert all(int(x)==f*int(y) for x,y in zip(b[m],a[m]))
    r,s=[q for q in range(3) if q!=m]
    b[r]*=f.numerator;a[r]*=f.denominator
    b[m]=a[m]
    # The common mode can absorb the shared denominator if necessary.
    if f.denominator!=1:return None
    h,l=a[r].copy(),b[r].copy()
    p,q=a[s].copy(),b[s].copy()
    a[r]=h+u*l;b[r]=-v*h+(1-u*v)*l
    a[s]=(1-u*v)*p+v*q;b[s]=-u*p+q
    W=T.copy();W[i]=a;W[j]=b
    return W
def create(t,u,v):
    i,j,k=3,10,18
    aa,bb,cc=terms[i];dd,ee,ff=terms[j]
    assert np.array_equal(aa,dd)
    C=cc+ff;w=(1-t)*bb+t*ee
    g=terms[k];assert np.array_equal(C,g[2])
    X=np.stack([aa+u*g[0],(1-u*v)*w+v*g[1],C])
    Y=np.stack([(-v)*aa+(1-u*v)*g[0],(-u)*w+g[1],C])
    Z=np.stack([aa,bb-ee,t*cc+(t-1)*ff])
    T=terms.copy()
    for r in range(3):
        for z,S in zip((i,j,k),(X,Z,Y)):
            T[rot(z,r)]=np.roll(S,r,axis=0)
    return T

def create_independent(params):
    i,j,k=3,10,18
    aa,bb,cc=terms[i];dd,ee,ff=terms[j]
    assert np.array_equal(aa,dd)
    C=cc+ff
    g=terms[k];assert np.array_equal(C,g[2])
    T=terms.copy()
    for r,(t,u,v) in enumerate(params):
        w=(1-t)*bb+t*ee
        X=np.stack([aa+u*g[0],(1-u*v)*w+v*g[1],C])
        Y=np.stack([(-v)*aa+(1-u*v)*g[0],(-u)*w+g[1],C])
        Z=np.stack([aa,bb-ee,t*cc+(t-1)*ff])
        for z,S in zip((i,j,k),(X,Z,Y)):
            T[rot(z,r)]=np.roll(S,r,axis=0)
    return T
if __name__=='__main__':
 O=[]
 for par in product(((0,0,-1),(0,1,1)),repeat=3):
    T=create_independent(par);D=contacts(T)
    assert len(D)==9 and np.array_equal(M,np.einsum('ia,ib,ic->abc',T[:,0],T[:,1],T[:,2]))
    O.append(dict(parameters=par,contacts=D,terms=T.tolist()))
 Path(a.out).write_text(json.dumps(O,indent=2))
 print('eight maximally connected seeds checked exactly',len(O),flush=True)
