#!/usr/bin/env python3
"""End-to-end exact local chart/axiswise/CRT fixture for two fused seed factors."""
from collections import defaultdict
from itertools import product
from math import gcd
import json


class Chart:
    def __init__(self,p,L):
        self.p,self.L=p,L
        self.step=L//p
        self.dim=L-self.step
        self.zero=(0,)*self.dim
        self.one=(1,)+(0,)*(self.dim-1)
        self.root=[self.reduce([0]*i+[1]) for i in range(L)]

    def reduce(self,c):
        n=self.dim
        while len(c)>n:
            k=len(c)-1
            v=c.pop()
            if v:
                for j in range(0,n,self.step):
                    c[k-n+j]-=v
        return tuple(c+[0]*(n-len(c)))

    def plus(self,a,b):
        return tuple(x+y for x,y in zip(a,b))

    def scale(self,a,c):
        return tuple(x*c for x in a)

    def times(self,a,b):
        c=[0]*(2*self.dim-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y: c[i+j]+=x*y
        return self.reduce(c)

    def inverse_difference_scaled(self,i,j):
        a=(j-i)%self.L
        q=self.L//gcd(self.L,a)
        out=self.zero
        for u in range(0,q,q//self.p):
            for k in range(u):
                out=self.plus(out,self.root[(a*k-i)%self.L])
        diff=self.plus(self.root[i],self.scale(self.root[j],-1))
        assert self.times(diff,out)==self.scale(self.one,self.p)
        return out

    def interpolation_scaled(self):
        out=[]
        for i in range(3):
            j,k=[j for j in range(3) if j!=i]
            a=self.times(self.inverse_difference_scaled(i,j),
                         self.inverse_difference_scaled(i,k))
            c=self.times(a,self.scale(self.plus(self.root[j],self.root[k]),-1))
            out.append(c)
        for d in range(3):
            s=self.zero
            for i,w in enumerate(out): s=self.plus(s,self.times(w,self.root[i*d%self.L]))
            assert s==self.scale(self.one,self.p**2 if d==1 else 0)
        return out

    def seed(self,u,weights):
        A=[]; B=[]; C=[]
        for i,j,s in product(range(2),range(2),range(3)):
            A.append({2*i:self.one,2*i+1:self.root[s],2*(1-i):self.root[u]})
            B.append({2+j:self.one,j:self.root[s]})
            C.append({2*i+j:self.times(self.root[u],weights[s])})
        return A,B,C

    def direct_local(self,A,B,C):
        out=defaultdict(lambda:self.zero)
        for va,vb,vc in zip(A,B,C):
            for (i,a),(j,b),(k,c) in product(va.items(),vb.items(),vc.items()):
                q=i,j,k
                out[q]=self.plus(out[q],self.times(self.times(a,b),c))
        return {k:v for k,v in out.items() if v!=self.zero}

    def axiswise(self,M,inp,n):
        size=len(M)
        tmp=[[self.zero for b in range(n)] for a in range(size)]
        for (a,b) in product(range(size),range(n)):
            for c,v in M[a].items():
                tmp[a][b]=self.plus(tmp[a][b],self.times(v,inp[c][b]))
        out=[[self.zero for b in range(size)] for a in range(size)]
        for (a,b) in product(range(size),repeat=2):
            for c,v in M[b].items():
                out[a][b]=self.plus(out[a][b],self.times(v,tmp[a][c]))
        return out

    def assert_axiswise(self,M,n):
        inp=[[self.scale(self.root[(i+2*j)%self.L],i-2*j+1)
              for j in range(n)] for i in range(n)]
        evaluated=self.axiswise(M,inp,n)
        for a,b in product(range(len(M)),repeat=2):
            q=self.zero
            for (i,x),(j,y) in product(M[a].items(),M[b].items()):
                q=self.plus(q,self.times(self.times(x,y),inp[i][j]))
            assert q==evaluated[a][b]
        return len(M)**2

def transpose(rows,n):
    out=[{} for _ in range(n)]
    for i,row in enumerate(rows):
        for j,v in row.items():
            out[j][i]=v
    return out

def target(k):
    a,b,c=k
    A=(a//4,a%4); B=(b//4,b%4); C=(c//4,c%4)
    return int(all(A[z]//2==C[z]//2 and A[z]%2==B[z]//2 and B[z]%2==C[z]%2
                   for z in (0,1)))

def replay_chart(p,L):
    R=Chart(p,L)
    w=R.interpolation_scaled()
    table=defaultdict(lambda:R.zero)
    axiswise=0
    for u in range(L):
        A,B,C=R.seed(u,w)
        if u in (0,1,L-1):
            axiswise+=R.assert_axiswise(A,4)+R.assert_axiswise(B,4)
            axiswise+=R.assert_axiswise(transpose(C,4),12)
        local=R.direct_local(A,B,C)
        assert len(local)==12
        final_weight=R.root[(-2*u)%L]
        for (i,a),(j,b) in product(local.items(),repeat=2):
            k=tuple(4*x+y for x,y in zip(i,j))
            v=R.times(R.times(a,b),final_weight)
            table[k]=R.plus(table[k],v)
    scale=L*p**4
    actual={}
    for k in product(range(16),repeat=3):
        v=table[k]
        assert v==R.scale(R.one,scale*target(k)),(p,k,v)
        actual[k]=v[0]
    return scale,actual,axiswise

if __name__=='__main__':
    a,A,n=replay_chart(2,8)
    b,B,m=replay_chart(3,9)
    c=pow(a,-1,b)
    d=(1-a*c)//b
    assert c*a+d*b==1
    for i in A:
        assert c*A[i]+d*B[i]==target(i)
    print(json.dumps({
        "axiswise_Kronecker_transform_coordinates": n+m,
        "Brent_positions_per_chart_and_final_CRT":len(A),
        "coefficient_target":"ordinary square side four",
        "declared_slot_budget_per_evaluation":12**2,
        "nonconstant_seed_evaluations_by_chart":[8,9],
        "prime_power_chart_multipliers":[a,b],
        "nonzero_Brent_targets":sum(map(target,A))
    },sort_keys=True,indent=2))
