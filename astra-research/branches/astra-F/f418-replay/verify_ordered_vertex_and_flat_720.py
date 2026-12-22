from pathlib import Path
from itertools import product
import json,hashlib
import numpy as np
P=Path(__file__).resolve().parent
D=P.parent.parent/'astra-D'
pp=D/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
pg=D/'verify-D1071-DPS48-all-ring-8x12x12-rank720.json'
sha='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
shb='43cc600e36ef305dfede5d8daa7f83b1210f3ef8663d180ced8039da79afd7eb'
assert hashlib.sha256(pp.read_bytes()).hexdigest()==sha and hashlib.sha256(pg.read_bytes()).hexdigest()==shb
Z=json.loads(pp.read_text())['slot_factors'];R=json.loads(pg.read_text());assert len(Z)==48
def prod(T):
    p=1
    for t in T:p*=t
    return p
E=[[0]*6 for _ in range(3)]
degper=[];costper=[];nz=0
for S in Z:
    K=[];H=[]
    for a,L in enumerate(S):
        assert len(L)==16 and any(c for d,c in L)
        for e,c in L:
            assert len(e)==6 and all(type(x)==int and x>=0 for x in e)
            assert all(x==0 for k,x in enumerate(e) if k//2!=a)
            assert all(len(u)==3 and all(type(x)==int and x>=0 for x in u)
                       and type(v)==int and v!=0 and u[(a+2)%3]==0 for u,v in c)
            assert len(set(tuple(u) for u,v in c))==len(c)
            E[a]=[max(x,y) for x,y in zip(E[a],e)]
            nz+=bool(c)
        K.append(sum(bool(c)for e,c in L))
    assert all(K)
for S in Z:
    deg=[]
    bound=[]
    for a,L in enumerate(S):
        deg.append([max(u[j]+E[a][2*j]+E[a][2*j+1]-e[2*j]-e[2*j+1]for e,c in L for u,v in c)for j in range(3)])
        bound.append(max(sum(abs(v)for u,v in c)*2**sum(E[a][i]-e[i]for i in (1,3,5))for e,c in L))
    degper.append([sum(x)for x in zip(*deg)]);costper.append(prod(bound))
EC=[sum(x)for x in zip(*E)]
B0=sum(costper)+2**sum(EC[i]for i in (1,3,5))
G=[max(max(u[j]for u in degper),sum(EC[2*j:2*j+2]))for j in range(3)]
packing=B0+2
T=[packing,packing**(G[0]+1),packing**((G[0]+1)*(G[1]+1))]
V=[x for t in T for x in (t,t-1)]
H0=prod(z**m for z,m in zip(V,EC))
H={}
for S in Z:
    L=[]
    for a,Rr in enumerate(S):
        F=[]
        for i,(e,c)in enumerate(Rr):
            if c:F.append((i,sum(v*prod(z**k for z,k in zip(T,u))for u,v in c)*prod(z**(mm-dd)for z,mm,dd in zip(V,E[a],e))))
        L.append(F)
    for (i,u),(j,v),(k,w) in product(*L):H[i,j,k]=H.get((i,j,k),0)+u*v*w
for i,j,k in product(range(16),repeat=3):
    i0,j0=divmod(i,4);j1,k0=divmod(j,4);k1,i1=divmod(k,4)
    assert H.get((i,j,k),0)==H0*int(i0==i1 and j0==j1 and k0==k1)

sizes=(2,3,3);T0=[np.array(W,dtype=np.int64)for W in R['companions']]
D0=[np.array(V,dtype=np.int64)for V in R['inner_recipe']]
assert tuple(V.shape for V in D0)==((15,2,3),(15,3,3),(15,2,3))
# Derive companion inverses independently by integer adjugate on sizes 2 and 3.
from itertools import permutations
def det(M):
    q=len(M)
    return sum(((-1)**sum(s[i]>s[j] for i in range(q)for j in range(i+1,q)))*prod(int(M[i,s[i]])for i in range(q))for s in permutations(range(q)))
def adjinv(M):
    d=det(M);assert abs(d)==1
    n=len(M)
    C=np.array([[(-1)**(a+b)*det(np.delete(np.delete(M,a,0),b,1))*d for b in range(n)] for a in range(n)],dtype=np.int64).T
    assert np.array_equal(C@M,np.eye(n,dtype=np.int64))
    return C
Ti=[(adjinv(M),adjinv(M-np.eye(len(M),dtype=np.int64)))for M in T0]
Pows={}
def mat(j,u,v,w):
    key=(j,u,v,w)
    if key not in Pows:
        R=np.eye(sizes[j],dtype=np.int64)
        for s,T in zip((u,v,w),(T0[j],*Ti[j])):
            for _ in range(s):R=R@T
        Pows[key]=R
    return Pows[key]

MM=[np.array(A,dtype=np.int64)for A in R['term_factors']]
assert tuple(A.shape for A in MM)==((720,96),(720,144),(720,96))
for a in R['term_factors']:
    assert all(type(u)==int for r in a for u in r)
dim=(8,12,12)
for h,S in enumerate(Z):
    for a,L in enumerate(S):
        b=(a+1)%3
        s,t=(a,b) if a<2 else (b,a)
        Q=np.zeros((15,4*sizes[s],4*sizes[t]),dtype=np.int64)
        for j,(e,c)in enumerate(L):
            u,v=divmod(j,4)
            x,y=(u,v)if a<2 else (v,u)
            for k,q in c:
                X=mat(s,k[s],e[2*s],e[2*s+1]);Y=mat(t,k[t],e[2*t],e[2*t+1])
                for i,M in enumerate(D0[a]):
                    Q[i,x*sizes[s]:(x+1)*sizes[s],y*sizes[t]:(y+1)*sizes[t]]+=q*(X.T@M@Y.T if a<2 else X@M@Y)
        assert np.array_equal(Q.reshape(15,-1),MM[a][15*h:15*h+15])
def sparse_brent(M,abc):
    D={}
    for S in zip(*M):
        T=[[(i,int(v))for i,v in enumerate(R)if v]for R in S]
        assert all(T)
        for (i,u),(j,v),(k,w) in product(*T):D[i,j,k]=D.get((i,j,k),0)+u*v*w
    n,m,k=abc
    for a,b,c in product(range(n*m),range(m*k),range(n*k)):
        i,j=divmod(a,m);j1,l=divmod(b,k);i1,l1=divmod(c,k)
        assert D.get((a,b,c),0)==int(i==i1 and j==j1 and l==l1)
    return n*m*m*k*n*k
hs=sparse_brent([v.reshape((15,-1))for v in D0],sizes)
big=sparse_brent(MM,dim)
assert hashlib.sha256(json.dumps([A.tolist()for A in D0]).encode()).hexdigest()==R['inner_recipe_sha256']
assert R['source_sha']==sha
assert big==1327104
active2=sum(all(np.any(x%2)for x in t)for t in zip(*MM));assert active2==720
result={'status':'PASS','d1069_sha':sha,'d1071_sha':shb,'sparse_scalar_entries':nz,
        'universal_coefficients_exact':4096,'integer_packing_base':packing,'coordinate_degree_bounds':G,
        'vertex_coefficient_ordered_slots_matched':3*720,'exact_inner_coefficients':hs,
        'exact_flat_coefficients':big,'active_mod2':active2}
print(json.dumps(result,indent=2))
(P/'result.json').write_text(json.dumps(result,indent=2)+'\n')

