from collections import Counter,defaultdict
from itertools import product,combinations
from pathlib import Path
from math import gcd
import json,numpy as np
P=Path(__file__).parent
D=P.parent.parent/'astra-D'
root=P.parent.parent.parent.parent
catalog=json.loads((root/'.local/ref/renew/solven.json').read_text())['schemes']
pinbase={}
for d in catalog:
    if 'Z' in d.get('fields',[]) and not d.get('commutative'):
        q=tuple(sorted(d['format']));pinbase[q]=min(pinbase.get(q,100000000),d['rank'])
sources=[
    (D/'verify-D1071-DPS48-all-ring-8x12x12-rank720.json',(8,12,12)),
    (D/'verify-D1070-DPS48-all-ring-8x8x12-rank528.json',(8,8,12))]
def stem(V):
    R=next((x for x in V if any(x)),None)
    if R is None:return
    g=0
    for a in R:g=gcd(g,int(a))
    if next(a for a in R if a)<0:g=-g
    L=tuple(int(a)//g for a in R)
    k=next(i for i,a in enumerate(L)if a)
    if all(all(a*L[k]==r[k]*b for a,b in zip(r,L))for r in V):return L
def make_forms(X,q):
    m,n,p=q
    U=np.array(X['term_factors'][0],dtype=np.int64).reshape(-1,m,n)
    V=np.array(X['term_factors'][1],dtype=np.int64).reshape(-1,n,p)
    W=np.array(X['term_factors'][2],dtype=np.int64).reshape(-1,m,p)
    return U,V,W
def candidates(Z,q):
    U,V,W=Z
    for i,(A,B) in enumerate(((U.transpose(0,2,1),W.transpose(0,2,1)),(V.transpose(0,2,1),U),(W,V))):
        H=defaultdict(set);G=defaultdict(set)
        for t,(a,b) in enumerate(zip(A.tolist(),B.tolist())):
            h=stem(a);g=stem(b)
            if h is not None:H[h].add(t)
            if g is not None:G[g].add(t)
        best=(-1,None,None,False)
        for h,x in H.items():
            for g,y in G.items():
                det=sum(a*b for a,b in zip(h,g))
                if abs(det)==1 and len(x|y)>best[0]:best=(len(x|y),h,g,True)
        bestleft=max(((len(x),h)for h,x in H.items()),default=(0,None))
        bestright=max(((len(y),g)for g,y in G.items()),default=(0,None))
        if bestleft[0]>best[0]:best=(bestleft[0],bestleft[1],None,False)
        if bestright[0]>best[0]:best=(bestright[0],None,bestright[1],False)
        print('hyperplane',q,i,len(H),len(G),best[0],len(U)-best[0],flush=True)

def rectangle_crops(Z,q):
    U,V,W=Z;T=[U,V,W];m,n,p=q
    active={}
    N0=len(U)
    def packet(A,a,b):
        return sum(1<<int(i)for i in np.flatnonzero(A[:,a,b]))
    F=[[[packet(A,x,y)for y in range(A.shape[2])]for x in range(A.shape[1])]for A in T]
    def pack(row,mask):
        z=0
        for i,k in enumerate(row):
            if mask>>i&1:z|=k
        return z
    rows=[]
    for i,d in enumerate(q):
        g=[]
        for k in range(min(3,d)+1):
            p=[]
            for C in combinations(range(d),k):
                p.append(((1<<d)-1)^sum(1<<x for x in C))
            g.append(p)
        rows.append(g)
    D={}
    for i,j, x,y in ((0,1,0,1),(1,2,1,2),(2,0,0,2)):
        for a,b in product(range(4),repeat=2):
            D[x,y]={}if (x,y)not in D else D[x,y]
            for u,v in product(rows[x][a],rows[y][b]):
                M=F[i]
                z=0
                for c,d in enumerate(M):
                    if u>>c&1:z|=pack(d,v)
                D[x,y][u,v]=z
    results=[]
    for a,b,c in product(range(4),repeat=3):
        q1=(q[0]-a,q[1]-b,q[2]-c)
        besta=N0+1;best=None
        A,B,C=D[0,1],D[1,2],D[0,2]
        for x,y,z in product(rows[0][a],rows[1][b],rows[2][c]):
            K=(A[x,y]&B[y,z]&C[x,z]).bit_count()
            if K<besta:besta=K;best=(x,y,z)
        ref=pinbase.get(tuple(sorted(q1)))
        results.append((q1,besta,ref,best))
        if ref and besta<=ref:print('coordinate hit',q,q1,besta,ref,best,flush=True)
    return results

if __name__=='__main__':
    out={}
    for f,q in sources:
        D=json.loads(f.read_text());Z=make_forms(D,q);candidates(Z,q)
        o=rectangle_crops(Z,q);out[str(q)]=o
    (P/'result.json').write_text(json.dumps(out,indent=2)+'\n')

