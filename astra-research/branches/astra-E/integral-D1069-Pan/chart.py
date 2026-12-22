#!/usr/bin/env python3
"""A universal projected Laurent chart with removable one-dimensional scalar strips."""
from scalar_strips import *
MASK=(9,15,3)
OPTIONS=tuple([k for k in range(1,16)if all(
   labelmin(t[a],a,a,{j for j in range(4)if k>>j&1},int(a==1))
   +labelmin(t[(a-1)%3],a,(a-1)%3,{j for j in range(4)if k>>j&1},int(a==1))>=0 for t in S0)]
   for a in range(3))
def ids(mask):return tuple(j for j in range(4)if mask>>j&1)
@lru_cache(None)
def orders(a,mask):
    b=(a-1)%3;t=int(a==1);X=ids(mask);Z=[]
    for j,L in enumerate(S0):
        p=labelmin(L[a],a,a,X,t)
        q=labelmin(L[b],a,b,X,t)
        assert p+q>=0
        Z.append((p,q))
    return Z
def spec(a,key): # list of (dimension, physical outer mask, companion type)
    R=[];T={};P=defaultdict(list);l=0
    for s,k,v in key:
        if s==1:
            inv=orders(a,k)
        else:
            assert s>=2
            D=companions(s,a,v);Ei=np.eye(s,dtype=np.int64)
            inv=(D,ip(D),ip(D-Ei))
        ix=len(R);R.append((s,k,inv))
        for j in ids(k):P[j].append((ix,s))
    U=[{}for _ in R]
    for j in range(4):
        for ix,s in P[j]:
            U[ix][j]=l;l+=s
    return R,U,l
def active(R,slot):
    return [t for t,(s,k,O)in enumerate(R)if s>=2 or (sum(O[slot])==0 and max(O[slot])<INF)]
def ranges(R,idx):
    M={};n=0
    for t in idx:
        M[t]=n;n+=R[t][0]
    return M,n

def rawmaps(conf,slot,layout=None,physical=None):
    if layout is None:specs,locations,n=zip(*(spec(a,x)for a,x in enumerate(conf)))
    else:specs,locations,n=layout
    live=[active(R,slot)for R in specs]
    bounds,leaf=zip(*(ranges(R,x)for R,x in zip(specs,live,strict=True)))
    C=[]
    for a in range(3):
        b=(a+1)%3;r,c=leaf[a],leaf[b]
        if a<2:T=np.zeros((r,c,n[a],n[b]),dtype=np.int64)
        else:T=np.zeros((c,r,n[b],n[a]),dtype=np.int64)
        @lru_cache(None)
        def P(v,u,side,e,p):
            d,k,O=specs[v][u]
            if d==1:
                t=int(v==1);k=O[slot][side]+e[2*v+t]
                z=(int(p==k)*(-1 if e[2*v+1]%2 else 1))if t==0 else (comb(p,k)if 0<=k<=p else 0)
                return np.array([[z]],dtype=np.int64)
            t,it,iv=O
            return np.linalg.matrix_power(t,p)@np.linalg.matrix_power(it,e[2*v])@np.linalg.matrix_power(iv,e[2*v+1])
        for u,v in itertools.product(live[a],live[b]):
            s,_,_=specs[a][u];t,_,_=specs[b][v]
            x,y=bounds[a][u],bounds[b][v]
            for (i,L),(j,Q) in itertools.product(locations[a][u].items(),locations[b][v].items()):
                e,Z=S0[slot][a][4*i+j];e=tuple(e)
                if a<2:
                    D=T[x:x+s,y:y+t,L:L+s,Q:Q+t]
                    for p,w in Z:D+=w*np.kron(P(a,u,0,e,p[a]),P(b,v,1,e,p[b]).T).reshape(s,t,s,t)
                else:
                    D=T[y:y+t,x:x+s,Q:Q+t,L:L+s]
                    for p,w in Z:D+=w*np.kron(P(b,v,1,e,p[b]).T,P(a,u,0,e,p[a])).reshape(t,s,t,s)
        C.append(T)
    # Do not require the nominal strip widths to survive simultaneous restrictions.
    # Return maximal per-coordinate live profiles in actual raw map (ordinary orientation).
    A,B,D=C
    ss=(np.flatnonzero(A.any(axis=(1,2,3))&D.any(axis=(1,2,3))),
        np.flatnonzero(A.any(axis=(0,2,3))&B.any(axis=(1,2,3))),
        np.flatnonzero(B.any(axis=(0,2,3))&D.any(axis=(0,2,3))))
    W=[A[ss[0]][:,ss[1]],B[ss[1]][:,ss[2]],D[ss[0]][:,ss[2]]]
    return tuple(map(len,ss)),W,n

def stock(conf,leafdef=classic):
    layout=tuple(zip(*(spec(a,x)for a,x in enumerate(conf))))
    phases=[[]for _ in range(3)];pr=[]
    for j in range(48):
        shape,U,s0=rawmaps(conf,j,layout)
        pr.append(shape)
        if not min(shape):continue
        L=leafdef(shape)
        for a,(D,F) in enumerate(zip(U,L,strict=True)):
            phases[a].append((F.reshape(len(F),-1)@D.reshape(D.shape[0]*D.shape[1],-1)).reshape(len(F),D.shape[2],D.shape[3]))
    return [np.concatenate(A)for A in phases],s0,pr
if __name__=='__main__':
    import random,time
    rr=random.Random(1069)
    R=[]
    for q in (0,2):
        for m in ((1,1,1),(9,15,3),(6,6,12),(8,7,8),(2,8,2),(4,8,4)):
            conf=tuple((((q,15,0),)if q else())+((1,k,0),)for k in m)
            A,s,slots=stock(conf,classic)
            v=valid(A,s)
            d=dict(conf=conf,shape=s,products=len(A[0]),integer_coefficients=v,slots=slots)
            print(d,flush=True);R.append(d)
    R+=[]
    (H/'exact-small-scalar-charts.json').write_text(json.dumps(R,indent=2)+'\n')
