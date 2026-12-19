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
Nseen=set();count=0;recs=[];hist=collections.Counter();two=0
radius=range(-a.radius,a.radius+1)
if __name__=='__main__':
 for t,u,v in product(radius,repeat=3):
    T=create(t,u,v)
    assert np.array_equal(M,np.einsum('ia,ib,ic->abc',T[:,0],T[:,1],T[:,2]))
    C=contacts(T);hist[len(C)]+=1
    if len(set((i,j) for i,j,h in C))!=len(C):two+=1
    if len(C)<=3:continue
    for i,j,h in C:
        if (i,j,h) in [(min(rot(3,r),rot(18,r)),max(rot(3,r),rot(18,r)),(2+r)%3) for r in range(3)]:continue
        for u1,v1 in product(range(-a.extra_flips,a.extra_flips+1),repeat=2):
            if u1==v1==0:continue
            W=flip(T,i,j,h,u1,v1)
            if W is None:continue
            A0=key(W)
            if A0 in Nseen:continue
            Nseen.add(A0);D=contacts(W)
            if len(set((i,j) for i,j,h in D))<len(D):
                assert np.array_equal(M,np.einsum('ia,ib,ic->abc',W[:,0],W[:,1],W[:,2]))
                nw=collections.Counter((i,j) for i,j,h in D)
                ii,jj=next(k for k,val in nw.items() if val>1)
                modes=sorted(h for i,j,h in D if (i,j)==(ii,jj))
                merged=merge(W,ii,jj,next(h for h in range(3) if h not in modes))
                R=[T0.tolist() for n,T0 in enumerate(W) if n not in (ii,jj)]+[merged]
                print('RANK22 CANDIDATE',t,u,v,i,j,h,u1,v1,flush=True)
                def fix(d):
                    if isinstance(d,Fraction):return str(d)
                    return int(d)
                Path(a.out).write_text(json.dumps(dict(candidate=R,source=dict(t=t,u=u,v=v,
                    fourth_flip=[i,j,h,u1,v1],pair=[ii,jj],contacts=D)),default=fix,indent=2))
                sys.exit(0)
            if len(D)>5:
                recs.append(dict(t=t,u=u,v=v,flip=[i,j,h,u1,v1],contacts=D))
    count+=1
 O=dict(radius=a.radius,seed_counts=dict(hist),postflip_seen=len(Nseen),postflip_many=recs[:200],preflip_direct=two)
 Path(a.out).write_text(json.dumps(O,indent=2))
 print({k:v for k,v in O.items() if k!='postflip_many'},'many',len(recs),flush=True)
