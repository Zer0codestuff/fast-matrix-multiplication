"""Finite exact symbolic search for face–edge identities under weaker color relations."""
from pathlib import Path
from itertools import product,permutations
from collections import Counter,defaultdict
from sympy import Matrix
import json,time

def lin(*args):
    G=defaultdict(int)
    for x in args:
        if isinstance(x,tuple):s,W=x
        else:s,W=1,x
        for k,v in W.items():G[k]+=v*s
    return {i:v for i,v in G.items()if v}
def var(*i):return {i:1}
def gauge(mode,i,j,b):
    if isinstance(mode,dict):
        p=mode.get((i,j),0)
        if b==2 and p&1:return lin((-1,var(0,i,j)))
        if b==3 and p&2:return lin((-1,var(1,i,j)))
        return var(b,i,j)
    if mode=='horiz':return lin(((1 if b%2==0 else -1),var(b//2,i,j)))
    if mode=='low':return lin((-1,var(2,i,j))) if b==3 else var(b,i,j)
    if mode=='low+pi':
        if b<2:return var(b,i,j)
        if i==j:return lin((-1,var(12))) if b==2 else var(12)
        return lin((1 if b==2 else -1,var(12)),(-1 if b==2 else 1,var(1,j,i)))
    if b<2:return var(b,i,j)
    if mode=='free':return var(b,i,j)
    if mode in ('A0','00'):
        if b==2:return lin((-1,var(0,i,j)))
        if mode=='00':return lin((-1,var(1,i,j)))
        return var(3,i,j)
    assert mode in ('sum','rows','columns','balanced','symmetric','antisymmetric','cycle')
    if mode=='sum':W=var(4,i,j)
    if mode=='rows':W=var(4,i)
    if mode=='columns':W=var(4,j)
    if mode=='balanced':W=lin(var(4,i),(-1,var(4,j)))
    if mode=='symmetric':W=var(4,*sorted((i,j)))
    if mode=='antisymmetric':W=lin(((1 if i<=j else -1),var(4,*sorted((i,j))))) if i!=j else {}
    if mode=='cycle':W=var(4,0 if (j-i)%3==1 else 1) if i!=j else var(4,i+2)
    return lin((-1,var(0 if b==2 else 1,i,j)),(1 if b==2 else -1,W))
def val(mode,t,k):
    kind,V,s=t
    def y(b,i,j):return gauge(mode,i,j,b)
    if kind=='cube':return lin(*(y(3*s,i,j)for i,j in zip(V,V[1:]+V[:1])))
    if kind=='tri':
        z=(-k)%3;w=V[z:]+V[:z];i,j,h=w
        return lin(y(2-s,j,h),y(1+s,h,i),(-1,y(3*s,i,j)))
    assert kind=='edge';i,j=V
    a,b,c,d=(y(g,i,j)for g in range(4));a1,b1,c1,d1=(y(g,j,i)for g in range(4))
    if mode=='free':
        ell=lambda i:var(9,i)
        uu=lambda i:var(10,i)
    elif mode in ('A0','low','low+pi'):ell=lambda i:{};uu=lambda i:var(10,i)
    elif mode=='horiz':ell=uu=lambda i:{}
    else:
        ell=lambda i:lin(y(0,i,i),y(2,i,i));uu=lambda i:lin(y(1,i,i),y(3,i,i))
    C=lin(c,d,ell(i));A=lin(a,c,ell(j));p=lin(b,c1,(-1,var(12)))
    r=(((lin((-1,c),(-1,d))),lin(b,d),lin((2,d1),var(11,3,i,j))),
       (C,p,lin(b1,d1,A,uu(i))),
       (lin(a,c),lin((2,a1),var(11,0,i,j)),lin(a,b)),
       (lin((-1,A)),lin(a1,b1,C,uu(j)),p))
    return r[s//3][(k+s%3)%3]

def run(pattern,reverse=0,diag=0):
    U=(0,1,2);ER=list(zip(U,U[1:]+U[:1]));C=dict(zip(ER,pattern))
    for i,j in ER:C[j,i]=reverse
    for i in U:C[i,i]=diag
    tags=[('cube',U,b)for b in (0,1)]
    tags.extend(('tri',U[i:]+U[:i],b)for i in U for b in (0,1))
    tags.extend(('edge',V,k)for V in permutations(range(3),2)for k in range(12))
    Q=[];T={};K=[]
    for t in tags:
        X,Y=val('free',t,0),val(C,t,2)
        if not X or not Y:continue
        s=-1 if t[0]=='cube' and t[2] else 1
        V=tuple((a,b,s*u*v)for (a,u),(b,v)in product(X.items(),Y.items()));K.append(t);Q.append(V)
        for a,b,w in V:T.setdefault((a,b),len(T))
    L=Matrix.zeros(len(T),len(K))
    for j,V in enumerate(Q):
        for a,b,w in V:L[T[a,b],j]=w
    H=L.nullspace();piv=[]
    for v in H:
        H0=[(k,str(u))for k,u in zip(K,v)if u]
        if any(t[0]!='edge'for t,_ in H0):piv.append(H0)
    return dict(pattern=pattern,reverse=reverse,diag=diag,pairs=len(K),scalar_rows=len(T),nullity=len(H),candidate_face_relations=piv)

if __name__=='__main__':
 R=[]
 for rev,diag in ((0,0),(3,3),(3,0),(0,3)):
    for U in ((0,0,0),(3,3,3),(3,3,0),(3,3,1),(3,3,2),(3,2,2),(3,1,1),(3,1,2),(3,1,0),(3,2,0),(1,1,1),(2,2,2),(1,1,2),(2,2,1)):
        J=run(U,rev,diag);print(U,rev,diag,[len(x)for x in J['candidate_face_relations']],flush=True);R.append(J)
 Path('B-E35-ODD-CSTAR-PARTIAL-ARC-PAIR-SYMBOLIC.json').write_text(json.dumps(R,indent=2)+'\n')
