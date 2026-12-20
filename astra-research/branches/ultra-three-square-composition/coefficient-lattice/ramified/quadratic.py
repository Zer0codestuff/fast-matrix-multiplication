#!/usr/bin/env python3
"""Exact degree-two carry obstruction at quadratic 2-adic ramification."""
from itertools import product,combinations
from pathlib import Path
import argparse,json,sys,time
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B))
from fused_carry import seeds,carry

def bits(x):
    while x:
        y=x&-x;yield y.bit_length()-1;x^=y

class Span:
    def __init__(self):self.p={};self.mask=0
    def red(self,v):
        while w:=v&self.mask:
            j=(w&-w).bit_length()-1;v^=self.p[j]
        return v
    def put(self,v):
        v=self.red(v)
        if not v:return False
        x=v&-v;self.mask|=x;self.p[x.bit_length()-1]=v;return True
    def dual(self,v):
        v=self.red(v);assert v
        w=v&-v
        for j,c in sorted(self.p.items(),reverse=True):
            if (c&w).bit_count()%2:w|=1<<j
        assert (v&w).bit_count()%2
        return w

def atoms(a,b,c):
    box=sum(c<<(j*16)for j in bits(b))
    return sum(box<<(i*256)for i in bits(a))

def cols(T):
    J=[]
    for t in T:
        for m,j in product(range(3),range(16)):
            q=list(t);q[m]=1<<j;J.append(atoms(*q))
    return J

def kernel(J):
    piv={};K=[]
    for j,c in enumerate(J):
        z=1<<j
        while c:
            i=(c&-c).bit_length()-1
            if i not in piv:piv[i]=(c,z);break
            d,w=piv[i];c^=d;z^=w
        if not c:K.append(z)
    return piv,K

def gaugebasis(T):
    R=[]
    for j,(a,b,c) in enumerate(T):
        R.extend([(a|(b<<16))<<(48*j),(a|(c<<32))<<(48*j)])
    for m,i,j in product(range(3),range(4),range(4)):
        h=(m-1)%3;v=0
        for k,t in enumerate(T):
            # matrix unit E_ij acts on row i from row j of mode m,
            # and on col j from col i on mode h, mod two.
            q=((t[m]>>(4*j))&15)<<(4*i)
            r=sum(((t[h]>>(4*l+i))&1)<<(4*l+j)for l in range(4))
            v|=(q<<(48*k+16*m))|(r<<(48*k+16*h))
        R.append(v)
    return R

def expand(v,n):return [tuple((v>>(48*k+16*m))&65535 for m in range(3))for k in range(n)]

def qterm(t,u):
    a,b,c=t;x,y,z=u
    return atoms(x,y,c)^atoms(x,b,z)^atoms(a,y,z)

def Q(T,U):
    z=0
    for t,u in zip(T,U):z^=qterm(t,u)
    return z

def pol(T,U,V):
    z=0
    for (a,b,c),(x,y,w),(X,Y,W) in zip(T,U,V):
        z^=atoms(x,Y,c)^atoms(X,y,c)^atoms(x,b,W)^atoms(X,b,w)^atoms(a,y,W)^atoms(a,Y,w)
    return z

def xorprod(v,J):
    r=0
    for i in bits(v):r^=J[i]
    return r

def audit(T,name,full):
    t0=time.monotonic();J=cols(T);P,K=kernel(J);S=Span()
    for c,w in P.values():assert S.put(c)
    R=carry(T);ordinary=S.red(R)==0
    G=Span();gg=[]
    for v in gaugebasis(T):
        assert xorprod(v,J)==0
        if G.put(v):gg.append(v)
    KK=[]
    for v in K:
        w=G.red(v)
        if G.put(w):KK.append(w)
    assert len(gg)+len(KK)==len(K)
    U=[expand(v,len(T))for v in KK];Z=[Q(T,v)for v in U]
    assert all(S.red(Q(T,expand(v,len(T))))==0 for v in gg)
    for x in Z:S.put(x)
    for a,b in combinations(U,2):S.put(pol(T,a,b))
    w=0 if S.red(R)==0 else S.dual(R)
    if w:
        assert all((c&w).bit_count()%2==0 for c in J)
        assert (w&R).bit_count()%2
        assert all((x&w).bit_count()%2==0 for x in Z)
        assert all((pol(T,a,b)&w).bit_count()%2==0 for a,b in combinations(U,2))
    print(name,'jacobian',len(P),'kernel',len(K),'gauge',len(gg),'nongauge',len(KK),'quadratic span',len(S.p)-len(P),'ordinary-compatible',ordinary,'quadratic-linear-compatible',not w,'time',round(time.monotonic()-t0,2),flush=True)
    return {'name':name,'jacobian':len(P),'kernel':len(K),'gauge':len(gg),'nongauge':len(KK),'quadratic_span':len(S.p)-len(P),'unramified_first_jet_compatible':ordinary,'quadratic_span_compatible':not w,'dual':list(bits(w)) if w else None,'ng_basis':[hex(v)for v in KK] if full and not w else None}

def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('--seed');a.add_argument('--data',type=Path);a.add_argument('--full',action='store_true');a.add_argument('--local',action='append',default=[],type=Path);o=a.parse_args()
    Z=[]
    T=[(n,t)for n,t,m in seeds()if not o.seed or o.seed==n]
    for f in o.local:
        rows=[list(map(int,s.split()))for s in f.read_text().splitlines()if s.strip()]
        if len(rows[0])==4:
            assert rows[0][:3]==[4,4,4] and rows[0][3]==len(rows)-1
            U=[tuple(sum((v%2)<<i for i,v in enumerate(row[j:j+16]))for j in (1,17,33))for row in rows[1:]if row[0]%2]
            T.append((f.name,[t for t in U if all(t)]))
        else:
            D=sum(rows,[]);r=int(D[0]);Q=list(map(int,D[1:]));assert len(Q)==3*r
            T.append((f.name,list(zip(Q[0::3],Q[1::3],Q[2::3]))))
    for n,t in T:Z.append(audit(t,n,o.full))
    if o.data:
        with o.data.open('x')as f:json.dump(Z,f,indent=2);f.write('\n')
if __name__=='__main__':main()
