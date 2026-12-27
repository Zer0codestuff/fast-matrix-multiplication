#!/usr/bin/env python3
"""Exact arithmetic and word-placement controls; not a substitute for exponent proof."""
from fractions import Fraction as F
from itertools import product, permutations
from collections import Counter
from math import ceil, prod
import json, random


def v(x): return (x[1]+x[2],x[0]+x[2],x[0]+x[1])
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def mul(x,k): return tuple(a*k for a in x)
def tri(p): return all(2*i<=sum(p) for i in p)
def inv(p): return tuple(F(sum(p)-2*i,2) for i in p)
def w(x):
    a,b,c=sorted(map(F,x),reverse=True)
    if c*(a+b)<=a*b: return a+b
    return (a*b+a*c+b*c)**2/(4*a*b*c)
def D(r):return sum(r)-1/sum(1/F(z) for z in r)
def repair(p,q):
    p,q=list(p),list(q)
    i=next((i for i in range(3) if p[i]>sum(p)-p[i]),None)
    if i is None:return tuple(p),tuple(q)
    j,k=[i0 for i0 in range(3) if i0!=i];d=p[i]-p[j]-p[k]
    L=q[j]+q[k]-d
    low=max(0,L-q[k]); high=min(L,q[j])
    if tri(q):low=max(low,F(L-q[i],2));high=min(high,F(L+q[i],2))
    assert low<=high
    qj=low;qk=L-qj
    p[j]+=q[j]-qj;p[k]+=q[k]-qk;q[j]=qj;q[k]=qk
    assert tri(p)
    return tuple(p),tuple(q)


def exponents():
    c=Counter();rng=random.Random(23619)
    rays=list(product(range(1,6),repeat=3))
    for _ in range(1000):
        x=tuple(F(rng.randrange(0,20),rng.randrange(1,9)) for i in range(3));y=tuple(F(rng.randrange(0,20),rng.randrange(1,9)) for i in range(3))
        assert w(x)>=max(v(x)) and w(add(x,y))<=w(x)+w(y)
        z=F(rng.randrange(0,10),7);assert w(mul(x,z))==w(x)*z;c['convex_homogeneous']+=1
        for r in rays[::11]:assert sum(p*q for p,q in zip(v(x),r))<=w(x)*D(r);c['contact_price']+=1
    for p in product(range(5),repeat=3):
      for q in product(range(5),repeat=3):
        if not tri(add(p,q)):continue
        pp,qq=repair(p,q);qq,pp=repair(qq,pp)
        assert tri(pp) and tri(qq) and add(p,q)==add(pp,qq)
        assert max(pp)<=max(p) and max(qq)<=max(q)  # uniform caps
        if not tri(p):assert w(inv(pp))<=max(p)
        if not tri(q):assert w(inv(qq))<=max(q)
        c['triangle_repair']+=1
    for _ in range(2000):
        B=tuple(F(rng.randrange(17),8) for i in range(3));E=tuple(F(rng.randrange(17),8) for i in range(3));pi=F(rng.randrange(33),8)
        mu=max(v(B))+F(rng.randrange(8),8);gam=mu+max(F(0),w(E)-pi);delta=pi+gam-mu;rho=w(B)
        assert w(E)<=delta
        if w(E):D0=mul(E,min(1,pi/w(E)));C0=tuple(e-d for e,d in zip(E,D0))
        else:D0=E;C0=E
        assert add(add(B,C0),D0)==add(B,E) and w(D0)<=pi and w(C0)+max(v(B))<=gam
        assert w(B)+w(C0)<=rho+gam-mu;c['three_shape_budget']+=1
    for ai,pii,mui in product(range(9),repeat=3):
        a,pi,mu=F(ai,4),F(pii,4),F(mui,4)
        if mu<max(0,2*a-pi):continue
        d=min(a,4*pi/9);b=min(a-d,mu/2);cc=a-d-b
        assert 9*(b+cc)/4==max(0,9*a/4-pi)
        assert 9*cc/4+2*b==max(0,2*a-8*pi/9,9*a/4-pi-mu/8)
        c['square_formula']+=1
    A=(F(2),F(1),F(1));B=(F(1,2),)*3;E=(F(3,2),F(1,2),F(1,2));r=(F(3),F(1),F(1)) # actual optimizer solved below
    assert add(B,E)==A and w(E)==F(49,24) and w(B)==F(9,8) and w(A)==F(25,8)
    # For E=(1.5,.5,.5), v=(1,2,2); the normalized derivative has h/r=(5,1,1)/7.
    r=(F(1),F(5),F(5));assert sum(i*j for i,j in zip(v(E),r))==w(E)*D(r)
    assert w(B)-(w(A)-w(E))==F(1,24);c['rectangular_contact_gap']+=1
    return dict(c)

# Finite bilinear formula. Coefficients are sparse dicts on base indices.
def classical(a,b,c):
    return ((a,b,c),[({(i,h):1},{(h,j):1},{(i,j):1}) for i,h,j in product(range(a),range(b),range(c))])
def S(*terms):return dict(terms)
def strassen():
    A,B,C,D=(0,0),(0,1),(1,0),(1,1)
    return ((2,2,2),[
        (S((A,1),(D,1)),S((A,1),(D,1)),S((A,1),(D,1))),
        (S((C,1),(D,1)),S((A,1)),S((C,1),(D,-1))),
        (S((A,1)),S((B,1),(D,-1)),S((B,1),(D,1))),
        (S((D,1)),S((C,1),(A,-1)),S((A,1),(C,1))),
        (S((A,1),(B,1)),S((D,1)),S((A,-1),(B,1))),
        (S((C,1),(A,-1)),S((A,1),(B,1)),S((D,1))),
        (S((B,1),(D,-1)),S((C,1),(D,1)),S((A,1)))])

class Machine:
    def __init__(self,P):self.P=P;self.live=[0]*P;self.peak=[0]*P;self.ops=[0]*P;self.net=[0]*P;self.c=Counter();self.offset=0
    def allocate(self,r,s,group,offset=0):
        own=[group[(offset+i)%len(group)] for i in range(r*s)];a=(r,s,[0]*(r*s),own)
        for p in own:self.live[p]+=1;self.peak[p]=max(self.peak[p],self.live[p]);self.c['allocated_words']+=1
        return a
    def free(self,a):
        for p in a[3]:self.live[p]-=1;assert self.live[p]>=0
    def read(self,a,i,j,p):
        r,s,d,o=a
        if i>=r or j>=s:self.c['virtual_zero_reads']+=1;return 0
        k=i*s+j;self.send(o[k],p);return d[k]
    def send(self,p,q):
        if p!=q:self.net[p]+=1;self.net[q]+=1;self.c['actual_messages']+=1
    def encode(self,A,formula,shape,group,offset):
        r,s=shape;out=self.allocate(r,s,group,offset)
        for i,j in product(range(r),range(s)):
            k=i*s+j;p=out[3][k];z=0
            for (u,v),sgn in formula.items():z+=sgn*self.read(A,u*r+i,v*s+j,p);self.ops[p]+=2
            out[2][k]=z
        return out
    def accumulate(self,C,T,W):
        R,S=C[:2];r,s=T[:2]
        for (u,v),sgn in W.items():
          for i,j in product(range(r),range(s)):
            I,J=u*r+i,v*s+j
            if I>=R or J>=S:continue
            k=I*S+J;p=C[3][k];C[2][k]+=sgn*self.read(T,i,j,p);self.ops[p]+=2;self.c['literal_decoder_cells']+=1
    def leaf(self,A,B,group):
        p=group[0];r,h=A[:2];h0,s=B[:2];assert h==h0
        aa=[self.read(A,i,j,p) for i,j in product(range(r),range(h))];bb=[self.read(B,i,j,p) for i,j in product(range(h),range(s))]
        # Extra complete local input bank, physically accounted for.
        self.live[p]+=len(aa)+len(bb);self.peak[p]=max(self.peak[p],self.live[p])
        C=self.allocate(r,s,[p]);self.free(A);self.free(B)
        for i,j in product(range(r),range(s)):
            C[2][i*s+j]=sum(aa[i*h+t]*bb[t*s+j] for t in range(h));self.ops[p]+=2*h;self.c['literal_local_products']+=h
        self.live[p]-=len(aa)+len(bb);self.c['local_leaves']+=1;return C
    @staticmethod
    def shapes(A,B,base):
        r,h=A[:2];hh,s=B[:2];assert h==hh
        a,b,c=base
        return ((ceil(r/a),ceil(h/b)),(ceil(h/b),ceil(s/c)))
    def solveD(self,A,B,levels,base,G):
        if not levels:return self.leaf(A,B,G)
        dims,terms=base;R=len(terms);assert len(G)>=R**levels
        r,s=A[0],B[1];shA,shB=self.shapes(A,B,dims)
        groups=[];begin=0
        for k in range(R):
            end=(k+1)*len(G)//R;groups.append(G[begin:end]);begin=end
        children=[(self.encode(A,U,shA,g,0),self.encode(B,V,shB,g,shA[0]*shA[1]),g,W) for (U,V,W),g in zip(terms,groups)]
        self.free(A);self.free(B);self.c['breadth_nodes']+=1
        vals=[(self.solveD(a,b,levels-1,base,g),W) for a,b,g,W in children]
        C=self.allocate(r,s,G)
        for T,W in vals:self.accumulate(C,T,W);self.free(T)
        return C
    def solveC(self,A,B,levels,baseC,baseD,levelsD,G,off):
        if not levels:return self.solveD(A,B,levelsD,baseD,G)
        dims,terms=baseC;r,s=A[0],B[1];shA,shB=self.shapes(A,B,dims)
        C=self.allocate(r,s,G,off);off+=r*s;self.c['depth_nodes']+=1
        for U,V,W in terms:
            a=self.encode(A,U,shA,G,off);b=self.encode(B,V,shB,G,off+shA[0]*shA[1]);T=self.solveC(a,b,levels-1,baseC,baseD,levelsD,G,off+shA[0]*shA[1]+shB[0]*shB[1]);self.accumulate(C,T,W);self.free(T)
        self.free(A);self.free(B);return C

def schedules():
    rng=random.Random(73129);tot=Counter();samples=[]
    bases=[strassen(),classical(2,2,3),classical(2,3,2),classical(3,2,2)]
    for i,(base1,base2) in enumerate(product(bases,bases)):
      for lc,ld in [(0,1),(1,0),(1,1),(2,1),(1,2)]:
        P=len(base2[1])**ld*(1+(i%3==0));G=list(range(P));a,b,c=[rng.randrange(3,10) for _ in range(3)];M=Machine(P)
        # In constant-memory-like ownership cases, parent intervals are physically spread by cyclic offsets.
        if (i+lc+ld)%4==0:a,b,c=3,3,3
        A=M.allocate(a,b,G);B=M.allocate(b,c,G,a*b);A[2][:]=[rng.randrange(-5,6) for _ in A[2]];B[2][:]=[rng.randrange(-5,6) for _ in B[2]]
        truth=[sum(A[2][x*b+h]*B[2][h*c+y] for h in range(b)) for x,y in product(range(a),range(c))]
        T=M.solveC(A,B,lc,base1,base2,ld,G,a*b+b*c);assert T[2]==truth
        # All underlying words (including virtual ragged zero cases) and max processor counters are exact.
        expected=len(base1[1])**lc*len(base2[1])**ld;assert M.c['local_leaves']==expected
        assert sum(M.net)==2*M.c['actual_messages'];M.free(T);assert sum(M.live)==0
        # Finite-case bound with ample constant for the largest base incidence and stacks.
        d=tuple(ceil(i/(j**lc*k**ld)) for i,j,k in zip((a,b,c),base1[0],base2[0]));physical=max(d[0]*d[1],d[0]*d[2],d[1]*d[2]);Cnodes=len(base1[1])**lc
        assert max(M.peak)<=32*(physical+lc+ld+1)
        assert max(M.net)<=256*Cnodes*(lc+ld+1)*physical
        assert max(M.ops)<=256*Cnodes*(lc+ld+1)*max(prod(d),physical)
        tot.update(M.c);tot['exact_output_cells']+=a*c;tot['schedules']+=1
        samples.append([P,[a,b,c],lc,ld,max(M.peak),max(M.net),max(M.ops)])
    return dict(tot),samples

if __name__=='__main__':
    counts=exponents();assert counts['triangle_repair']>10000
    schedule,samples=schedules();print(json.dumps({'exponent_controls':counts,'exact_distributed':schedule,'sample_maxima':samples},sort_keys=True,indent=2))
