#!/usr/bin/env python3
"""Replay the universal colorful quotient, virtual writes and physical decoding."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import ceil, log
from pathlib import Path
from random import Random
import json

RNG=Random(2261705)


def power(e):
    return Fraction(1<<e) if e>=0 else Fraction(1,1<<-e)


def efloor(x):
    e=x.numerator.bit_length()-x.denominator.bit_length()
    return e if x>=power(e) else e-1


def bucketer(G):
    assert len(set(G))==len(G)
    L=Counter(a for a,b in G)
    R=Counter(b for a,b in G)
    H=defaultdict(list)
    for a,b in G:
        H[(L[a].bit_length()-1,R[b].bit_length()-1)].append((a,b))
    F=max(H.values(),key=len)
    m=len(F)
    assert m*(len(G).bit_length()**2)>=len(G)
    M=max(Counter(a for a,b in F).values())
    N=max(Counter(b for a,b in F).values())
    assert M*N*m<=4*len(G)**2
    a=m//M
    b=min(m//N,m//a)
    assert a*b<=m and (2*a*b>=m or 16*a*b*len(G)**2>=m**3)
    return F,a,b


def cover(G):
    H,a,b=bucketer(G)
    V=sorted(set(x for x,y in G))
    W=sorted(set(y for x,y in G))
    C=[]
    D={}
    for s in range(ceil(16*log(2*len(G)))):
        U={x:RNG.randrange(a) for x in V}
        Vv={y:RNG.randrange(b) for y in W}
        C.append((U,Vv))
        for x,y in H:
            D[(U[x],Vv[y])]=(s,x,y)
        if len(D)==a*b:
            break
    assert len(D)==a*b and all((x,y) in G for s,x,y in D.values())
    return a,b,C,D,len(H)


class VirtualRows:
    def __init__(self, rows,labels):
        self.rows=rows
        self.labels=labels
        self.mutable={}
    def read(self,x,k):
        if (x,k) in self.mutable:
            return self.mutable[x,k]
        return self.rows[self.labels[x]][k]
    def store(self,x,k,z):
        self.mutable[x,k]=z


def eval_mask(G,w):
    a,b,C,D,m=cover(G)
    A=[[None if RNG.randrange(3)==0 else RNG.randint(-31,31) for _ in range(w)] for i in range(a)]
    B=[[None if RNG.randrange(3)==0 else RNG.randint(-31,31) for _ in range(w)] for j in range(b)]
    A[0]=[0 if a==1 else None]*w
    B[0]=[0 if b==1 else None]*w
    M=31
    g=(w-1).bit_length()+4
    XA=[[power(-g*(v+M+1)+2) if v is not None else Fraction(0) for v in x] for x in A]
    XB=[[power(-g*(v+M)) if v is not None else Fraction(0) for v in x] for x in B]
    pairs=[]
    writes=0
    inputs={}
    Gset=set(G)
    for s,(u,v) in enumerate(C):
        XA_v=VirtualRows(XA,u)
        XB_v=VirtualRows(XB,v)
        for W in (XA_v,XB_v):
            V=defaultdict(list)
            for x,i in W.labels.items():
                V[i].append(x)
            alias=[src for src in V.values() if len(src)>1]
            if alias:
                i,j=alias[0][:2]
                need=W.read(j,0)
                W.store(i,0,Fraction(17))
                assert W.read(i,0)==17 and W.read(j,0)==need
                del W.mutable[i,0]
                writes+=1
        inputs[s]=(XA_v,XB_v)
    zeros=0
    for (i,j),(s,x,y) in D.items():
        assert (x,y) in Gset
        vv=[A[i][k]+B[j][k] for k in range(w) if A[i][k] is not None and B[j][k] is not None]
        W,V=inputs[s]
        actual=sum((W.read(x,k)*V.read(y,k) for k in range(w)),Fraction(0))
        if not vv:
            assert actual==0
            zeros+=1
        else:
            assert actual>0
            for z in [actual/2,actual,2*actual]:
                assert -(efloor(z)//g)-2*M-1==min(vv)
                pairs.append((i,j))
    return dict(edges=len(G),bucket_edges=m,a=a,b=b,selected_edges=a*b,width=w,
                cover_colorings=len(C),floating_intervals=len(pairs),zero_outputs=zeros,independent_virtual_alias_writes=writes)


def exhaustive():
    graphs=[[(0,0),(0,1),(1,0),(1,2),(2,0),(2,2),(3,3),(3,0)],
            [(0,0),(0,1),(1,0),(1,1),(2,2),(2,3),(3,2),(3,3)],
            [(i,j) for i in range(4) for j in range(4)]]
    checked=0
    for G in graphs:
        H,a,b=bucketer(G)
        for i,j in product(range(a),range(b)):
            mu=Fraction(len(H),a*b)
            den=0
            s1=s2=nz=0
            for u in product(range(a),repeat=4):
                for v in product(range(b),repeat=4):
                    X=sum(u[x]==i and v[y]==j for x,y in H)
                    den+=1
                    s1+=X
                    s2+=X*X
                    nz+=bool(X)
            assert Fraction(s1,den)==mu and Fraction(s2,den)<=4*mu*mu and nz*4>=den
            checked+=den
    return checked


def fixtures():
    bridge=[(0,j) for j in range(1200)]+[(i,1201) for i in range(1,901)]
    matching=[(i,i) for i in range(1250)]
    complete=list(product(range(29),range(45)))
    mixed=[(i,j) for i in range(109) for j in range(87)
           if RNG.random()<(0.7 if i%17==0 or j%19==0 else 0.095)]
    bicliques=[(u+8*k,v+20*k) for u in range(8) for v in range(20) for k in range(9)]
    center_left=[(0,j) for j in range(1500)]
    center_right=[(i,0) for i in range(1500)]
    return dict(bridge=bridge,matching=matching,complete=complete,mixed_degrees=mixed,
                separate_bicliques=bicliques,pure_left_star=center_left,pure_right_star=center_right)



def integrated_apsp():
    n,w,M=13,4,729
    g=(w-1).bit_length()+4
    G=[(i,j) for i in range(9) for j in range(7) if (i*j+3*i+j)%13<8]
    a,b,C,D,_=cover(G)
    heights=[RNG.randint(-12,12) for _ in range(n)]
    orig=[[None]*n for _ in range(n)]
    for i,j in product(range(n),repeat=2):
        if i==j:
            orig[i][j]=0
        elif RNG.random()<0.5:
            orig[i][j]=RNG.randrange(18)+heights[i]-heights[j]
    ref=[v[:] for v in orig]
    for k,i,j in product(range(n),repeat=3):
        q,r=ref[i][k],ref[k][j]
        if q is not None and r is not None and (ref[i][j] is None or q+r<ref[i][j]):
            ref[i][j]=q+r
    mat=[v[:] for v in orig]
    blocks=0
    physical_reads=0
    for _ in range((n-1).bit_length()):
        nxt=[[None]*n for _ in range(n)]
        for t,u,v in product(range(0,n,a),range(0,n,b),range(0,n,w)):
            blocks+=1
            X=[[mat[i][k] if i<n and k<n else None for k in range(v,v+w)] for i in range(t,t+a)]
            Y=[[mat[k][j] if j<n and k<n else None for k in range(v,v+w)] for j in range(u,u+b)]
            X=[[None if z is None else power(-g*(z+M+1)+2) for z in row] for row in X]
            Y=[[None if z is None else power(-g*(z+M)) for z in row] for row in Y]
            for (i,j),(s,x,y) in D.items():
                if i+t>=n or j+u>=n:
                    continue
                q,r=C[s]
                A=VirtualRows(X,q)
                B=VirtualRows(Y,r)
                dot=sum((z*zz for k in range(w) if (z:=A.read(x,k)) is not None and (zz:=B.read(y,k)) is not None),Fraction(0))
                physical_reads+=1
                if dot:
                    weight=-(efloor(dot/2)//g)-2*M-1
                    if nxt[i+t][j+u] is None or weight<nxt[i+t][j+u]:
                        nxt[i+t][j+u]=weight
        mat=nxt
    assert mat==ref and any(z<0 for row in mat for z in row if z is not None)
    return dict(n=n,mask=len(G),logical_output_checks=n*n,padded_block_calls=blocks,physical_witness_reads=physical_reads)

if __name__=="__main__":
    stats={"exhaustive_moment_labelings":exhaustive(),"integrated_apsp":integrated_apsp()}
    stats["masks"]={key:eval_mask(G,7) for key,G in fixtures().items()}
    assert stats["masks"]["pure_left_star"]["a"]==1
    assert stats["masks"]["pure_right_star"]["b"]==1
    assert stats["masks"]["bridge"]["bucket_edges"]<stats["masks"]["bridge"]["edges"]
    out=json.dumps(stats,sort_keys=True,indent=2)+"\n"
    Path("ALL-MASKS-SUCCINCT-FLOAT-APSP-BARRIER-REPLAY.json").write_text(out)
    print(out,end="")
