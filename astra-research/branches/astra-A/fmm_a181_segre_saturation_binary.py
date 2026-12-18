"""Enumerate all binary rank-one directions inside true native product-span packets."""
from fmm_a180_parity_packet_geometry import *
import math

class Coord:
    def __init__(self,V):
        H={};self.B=[];self.H=H
        for x in V:
            y,c=self.rem(x)
            if y:
                h=y.bit_length()-1;H[h]=(y,c^(1<<len(self.B)));self.B.append(x)
    def rem(self,x):
        c=0
        while x:
            h=x.bit_length()-1;v=self.H.get(h)
            if v is None:break
            x^=v[0];c^=v[1]
        return x,c
    def to(self,x):
        y,c=self.rem(x);assert not y
        return c
    def from0(self,c):
        x=0
        for h in indices(c):x^=self.B[h]
        return x


def bar(v,S,b):return sum(v<<(i*b) for i in S)
def aligned(B,S,b):
    p=S[0]*b;m=(1<<b)-1;H={};D=[]
    for t in B:
        y=(t>>p)&m;x=t^bar(y,S,b)
        while x:
            k=x.bit_length()-1;v=H.get(k)
            if v is None:H[k]=(x,y);break
            x^=v[0];y^=v[1]
        else:
            assert y # independent source basis plus injective slice on the aligned kernel
            D.append(y)
    return D


def segre(V,cap):
    d=tuple(rowrank(u[k] for u in V) for k in range(3));order=sorted(range(3),key=lambda j:d[j]);Q=[Coord(v[j] for v in V) for j in order];D=[len(q.B) for q in Q];assert list(D)==sorted(d)
    X=[tuple(q.to(v[j]) for q,j in zip(Q,order)) for v in V]
    A=[];H={};o1,o2=D[1]*D[2],D[2]
    for u,v,w in X:
        h=z=bar(bar(w,list(indices(v)),o2),list(indices(u)),o1)
        while z:
            k=z.bit_length()-1
            if k not in H:H[k]=z;A.append(h);break
            z^=H[k]
    n=len(A);F=set();hist=Counter();total=0
    for u in range(1,1<<D[0]):
        M=aligned(A,list(indices(u)),o1)
        hist[len(M)]+=1
        if not M:continue
        for v in range(1,1<<D[1]):
            W=aligned(M,list(indices(v)),o2)
            if not W:continue
            total+=(1<<len(W))-1
            if total>cap:return None,d,n,hist,total
            e=[0]
            for w in W:e += [z^w for z in e]
            assert len(set(e))==len(e)
            for w in e[1:]:F.add((u,v,w))
    assert len(F)==total and set(X)<=F
    fresh=[]
    for v in sorted(F-set(X)):
        z=[0,0,0]
        for k,q,w in zip(order,Q,v):z[k]=q.from0(w)
        fresh.append(tuple(z))
    return fresh,d,n,hist,total


def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('matroid',type=Path);p.add_argument('geometry',type=Path);p.add_argument('out',type=Path);p.add_argument('--segre-cap',type=int,default=30000);p.add_argument('--packet-cap',type=int,default=35);a=p.parse_args();Z=json.loads(a.matroid.read_bytes());T=Z['column_directions'];S=json.loads(a.geometry.read_bytes())['geometry'];R=[];Zmax=S[-1]['source'];C=set()
    for k,W in enumerate(sorted((s for s in S if s['source']==Zmax and s['anchor']>=2),key=lambda s:(min(s['d']),s['old_columns']))):
        if k>=a.packet_cap:break
        I=W['ids'];V=[tuple(bits0(v) for v in T[i]) for i in I];S0,d,r,H,total=segre(V,a.segre_cap);assert W['d']==list(d) and W['packet_rank']==r
        Q=dict(columns=len(I),packet_directions=I,anchor=W['anchor'],factor_dims=d,linear_rank=r,full_rankone_count=total,complete=S0 is not None,first_mode_fiber_histogram=H,
               fresh_bit_factors=None if S0 is None else [[hex(f) for f in t] for t in S0]);R.append(Q)
        print({k:v if not isinstance(v,list) else len(v) for k,v in Q.items()},flush=True)
    with a.out.open('x') as q:json.dump(dict(source=str(a.matroid),geometry=str(a.geometry),results=R,
        scope='Complete enumeration over F2 of nonzero rank-one tensors in each selected single packet native span. No cross-packet directions.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
