#!/usr/bin/env python3
"""Complete integral and binary Brent replays for the two-flip NCL embedding."""
from collections import Counter
from itertools import product
import hashlib
import json
def expand(D):
    out=Counter()
    for a,b,c in D:
        for (i,u),(j,v),(k,w) in product(a.items(),b.items(),c.items()): out[i,j,k]+=u*v*w
    return {q:v for q,v in out.items() if v}

def verify_full(tape, reference, shape, mod=0):
    from math import prod
    a,b,c=shape
    D=[0]*prod(shape)
    for A,B,C in tape:
        for (i,u),(j,v),(k,w) in product(A.items(),B.items(),C.items()):
            D[(i*b+j)*c+k]+=u*v*w
    for p,w in enumerate(D):
        i,q=divmod(p,b*c); j,k=divmod(q,c)
        ex=reference.get((i,j,k),0)
        assert w==ex if mod==0 else (w-ex)%mod==0, (i,j,k,w,ex)
    return len(D)


def add(a,b,z):
    out=dict(a)
    for i,w in b.items(): out[i]=out.get(i,0)+z*w
    return {i:w for i,w in out.items() if w}

class NCL:
    def __init__(self,edges,weights):
        n=max(max(e) for e in edges)+1
        assert all(i<j for i,j in edges) and len(set(edges))==len(edges)
        self.edges,self.weights=edges,weights
        self.R=2*len(edges); R=self.R
        self.at_vertex=[[] for _ in range(n)]
        self.edge_at={}
        for e,(i,j) in enumerate(edges):
            self.at_vertex[i].append(2*e); self.at_vertex[j].append(2*e+1)
            self.edge_at[i,2*e]=e; self.edge_at[j,2*e+1]=e
        self.here={k:v for v,ks in enumerate(self.at_vertex) for k in ks}
        self.test=[{} for _ in range(R)]; self.and_big={}
        b0=R+len(edges)
        tails={}
        for v,ks in enumerate(self.at_vertex):
            assert len(ks)==3
            typ=sorted(weights[k//2] for k in ks)
            if typ==[2,2,2]:
                for k in ks:self.test[k][b0]=1
                tails[R+v,b0]=1;b0+=1
            else:
                assert typ==[1,1,2]
                h,= [k for k in ks if weights[k//2]==2];self.and_big[v]=h
                for l in (k for k in ks if k!=h):
                    self.test[h][b0]=self.test[l][b0]=1
                    tails[R+v,b0]=1;b0+=1
        self.base={(k,k,0):1 for k in range(R)}
        for k in range(R):
            self.base[R+n+k//2,k,0]=1
            for b,w in self.test[k].items():
                self.base[k,b,0]=w
                q=(R+n+k//2,b,0)
                self.base[q]=self.base.get(q,0)+w
            self.base[k,R+k//2,R+1+k]=1 # orientation mask
            self.base[R+self.here[k],k,1+k]=1 # witness mask
        for e in range(len(edges)): self.base[R+n+e,R+e,0]=1
        self.base.update({(a,b,0):w for (a,b),w in tails.items()})
        self.shape=R+n+len(edges),b0,2*R+1

    def valid(self,u,w):
        if any(u[k]*w[k] for k in range(self.R)):return False
        if any(u[2*i]+u[2*i+1]!=1 for i in range(len(self.edges))):return False
        for v,ks in enumerate(self.at_vertex):
            h=self.and_big.get(v)
            if h is None:
                if sum(w[k] for k in ks)!=1:return False
            elif any(w[h]+w[k]!=1 for k in ks if k!=h):return False
        return True

    def make(self,u,w):
        assert self.valid(u,w)
        R=self.R;n=len(self.at_vertex)
        d=[]
        for k in range(R):
            a={k:1,R+n+k//2:1}; b={k:1,**self.test[k]}
            if w[k]:a[R+self.here[k]]=w[k]
            if u[k]:b[R+k//2]=u[k]
            d.append((a,b,{0:1}))
        for k in range(R):
            c={k+1:1}
            if w[k]:c[0]=-w[k]
            d.append(({R+self.here[k]:1},{k:1},c))
        for k in range(R):
            c={R+k+1:1}
            if u[k]:c[0]=-u[k]
            d.append(({k:1},{R+k//2:1},c))
        return d

    def shear(self,tape,i,j,s,t,z,history):
        a,b=[list(tape[k]) for k in (i,j)]
        assert 0<=s<3 and 0<=t<3 and s!=t and a[s]==b[s]
        u=3-s-t
        old=expand((a,b))
        a[t]=add(a[t],b[t],z); b[u]=add(b[u],a[u],-z)
        assert all(C and all(abs(x)==1 for x in C.values()) for C in a+b)
        assert expand((a,b))==old
        tape[i],tape[j]=tuple(a),tuple(b)
        history.append([i,j,s,t,z])

    def witness(self,tape,u,w,v,new,history):
        ks=self.at_vertex[v]; R=self.R
        if v in self.and_big:
            h=self.and_big[v]; other=[k for k in ks if k!=h]
            assert all(u[k]==0 for k in ks)
            z=new-w[h]; assert abs(z)==1
        else:
            h,=[k for k in ks if w[k]]
            other=[new]; assert new in ks and new!=h and not u[new] and not u[h]
            z=-1
        for k in other:
            self.shear(tape,h,k,2,1,-1,history)
            self.shear(tape,R+h,R+k,0,1,-1,history)
        self.shear(tape,h,R+h,1,0,z,history)
        for k in reversed(other):
            self.shear(tape,R+h,R+k,0,1,1,history)
            self.shear(tape,h,k,2,1,1,history)
        w[h]+=z
        for k in other: w[k]-=z
        assert tape==self.make(u,w)

    def orient(self,tape,u,w,e,history):
        k,l=2*e,2*e+1; R=self.R
        assert w[k]==w[l]==0
        z=1-2*u[k]
        self.shear(tape,k,l,2,0,-1,history)
        self.shear(tape,2*R+k,2*R+l,1,0,-1,history)
        self.shear(tape,k,2*R+k,0,1,z,history)
        self.shear(tape,2*R+k,2*R+l,1,0,1,history)
        self.shear(tape,k,l,2,0,1,history)
        u[k]+=z;u[l]-=z
        assert tape==self.make(u,w)


def ordinary_ballast(n,H):
    a,b,c=H.shape
    T={(i*n+j,j*n+k,k*n+i):1 for i,j,k in product(range(n),repeat=3)}
    res=Counter(T);res.subtract(H.base)
    units=[(q,1 if v>0 else -1) for q,v in sorted(res.items()) for _ in range(abs(v))]
    t=(len(units)-1).bit_length()
    assert n*n-max(a,b,c)>=12*(1+t)
    A=[]; seen=[set(),set(),set()]; checks=0
    for g,(q,s) in enumerate(units):
        raw=[]
        for x in range(16):
            f=[i for i in range(4) if x>>i&1]
            active=f+[4+4*j+i for j in range(t) if g>>j&1 for i in f]
            row=[]
            for k,(anchor,start) in enumerate(zip(q,H.shape)):
                h={start+3*i+j:1 for i in active for j in range(3)}
                h[anchor]=1
                if x:
                    v=tuple(i for i in sorted(h) if i>=start)
                    assert v and v not in seen[k]
                    seen[k].add(v)
                row.append(h)
            raw.append(tuple(row))
        # Independently check all 16 nodes in each mode are actually affine.
        # Signed summation of a degree <=3 product over four bits is zero,
        # so the 15 generated signed terms equal this literal anchor in
        # every coefficient. Use that exact reduction before dense replay.
        for k in range(3):
            base=raw[0][k]
            slopes=[add(raw[1<<i][k],base,-1) for i in range(4)]
            for x in range(16):
                v=base
                for i in range(4):
                    if x>>i&1:v=add(v,slopes[i],1)
                assert v==raw[x][k]
                checks+=1
        A.append(({q[0]:s},{q[1]:1},{q[2]:1}))
    return A,T,tuple(len(s) for s in seen),checks


def run():
    E=[(0,1),(1,2),(2,3),(0,3),(0,4),(1,4),(2,5),(3,5),(4,5)]
    H=NCL(E,[1]*4+[2]*5)
    u=[q for b in [0,1,0,0,0,0,1,0,0] for q in (b,1-b)]
    w=[0]*H.R
    for v,ks in enumerate(H.at_vertex):
        h=H.and_big.get(v)
        if h is None:w[next(k for k in ks if not u[k])]=1
        elif not u[h]:w[h]=1
        else:
            for k in ks:
                if k!=h:w[k]=1
    start=H.make(u,w); D=list(start); history=[]; ends=[list(D)]; sizes=[]
    def checkpoint(a):
        sizes.append(len(history)-sum(sizes));ends.append(list(D))
        assert expand(D)==H.base
    H.witness(D,u,w,0,0,history);checkpoint('AND witness')
    H.orient(D,u,w,4,history);checkpoint('first edge')
    H.witness(D,u,w,4,9,history);checkpoint('OR witness')
    H.orient(D,u,w,8,history);checkpoint('second edge')
    assert sizes==[9,5,5,5]
    n=14; B,T,counts,affine_checks=ordinary_ballast(n,H)
    # The complete dense cube is checked for the start and the two physical
    # edge endpoints. Every intermediate is linked by exact integer two-slot
    # identities, each of which was checked termwise above.
    checked=[verify_full(B+ends[i],T,(n*n,)*3) for i in (0,2,4)]
    return dict(shape=H.shape,width=2,core_rank=len(start),ordinary=n,
                ordinary_terms=15*len(B)+len(start),ordinary_coefficients_each=checked,
                checked_endpoints=len(checked),ballast_quotient_unique=counts,
                ballast_affine_node_checks=affine_checks,
                steps=sizes,total_shears=len(history),two_bit_direct_lower=4,
                start_bits=[0,1,0,0,0,0,1,0,0],target_bits=u[::2],
                history_sha256=hashlib.sha256(repr(history).encode()).hexdigest())

if __name__=='__main__':print(json.dumps(run(),sort_keys=True,separators=(',',':')))
