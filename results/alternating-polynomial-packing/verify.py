#!/usr/bin/env python3
"""Exact local checks for alternating Pass lengths; no optional dependencies."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json


def mono(b=0, s=0, k=1):
    return {} if not k else {(b,s):k}


def add(*ps):
    d=defaultdict(int)
    for p in ps:
        for key,v in p.items(): d[key]+=v
    return {key:v for key,v in d.items() if v}


def scale(p,u):
    return {key:v*u for key,v in p.items() if v*u}


def pmul(*ps):
    out=mono()
    for p in ps:
        d=defaultdict(int)
        for (i,j),v in out.items():
            for (k,l),w in p.items(): d[i+k,j+l]+=v*w
        cap=max((j for i,j in d),default=1)
        # s^2=b*s+1+2*b, keeping b symbolic.
        for j in range(cap,1,-1):
            for i,l in list(d):
                if l==j:
                    v=d.pop((i,j))
                    d[i+1,j-1]+=v
                    d[i,j-2]+=v
                    d[i+1,j-2]+=2*v
        out=add(d)
    return out


def symbolic():
    o,b,s=mono(),mono(b=1),mono(s=1)
    a=add(o,scale(b,2))
    a2,s2=pmul(a,a),pmul(s,s)
    diff=add(a2,scale(s2,-1))
    left=(add(o,scale(b,4),pmul(b,b)),add(scale(a,4),scale(pmul(a,b),2)),a2)
    right=(diff,scale(pmul(s,diff),-2),pmul(s2,diff))
    for old,ls,rs in zip((1,4,1),left,right):
        assert pmul(s2,add(ls,scale(s2,-old)))==rs
    # One positivity-preserving orientation swap on the exact minimizing ray.
    assert add(pmul(b,s),a)==s2
    return 4


def radical_floor(x,bits=80):
    u=1<<bits
    k=isqrt((x.numerator*u*u)//x.denominator)
    l,h=F(k,u),F(k+1,u)
    assert l*l<=x<h*h
    return l,h


def q(x,y): return x*x+4*x*y+y*y


def step(x,y,c,j,rounded=True):
    if not j: return step(y,x,c,1,rounded)[::-1]
    if rounded: return x,y+(x+2*y+c-2)//c
    return x,y+(x+2*y)/c


def schedules():
    count=0
    for c in range(2,40):
        b=F(1,c); a=1+2*b
        lo,hi=radical_floor(b*b+4*a)
        lo,hi=(b+lo)/2,(b+hi)/2
        # Strict cubic defect, in a form using no logarithms or floating point.
        assert lo**4>a**3
        assert hi**4 < a**3*(1+b**3)**2
        # Alternating reaches the exact homogeneous eigen growth. Compare
        # using a one-sided enclosure of the model ray.
        for j in range(1,13):
            x,y=F(1),F(1)
            for i in range(j): x,y=step(x,y,c,1-i%2,False)
            assert q(x,y) <= hi**(2*j)*q(hi,1)
        for start in ((1,1),(1,4),(8,3)):
            first=q(start[0]*3-1,start[1]*3-1)
            for word in product(range(2),repeat=8):
                x,y=start
                for j,d in enumerate(word):
                    x,y=step(x,y,c,d)
                    assert q(3*x-1,3*y-1)>=first*lo**(2*(j+1))
                    count+=1
    return count


def shift(p,k,n):
    return [p[j-k] if 0<=j-k<len(p) else 0 for j in range(n)]


def target_stream(a,b,c,t,i,j):
    S=a+b-1
    right=[[0]*b for _ in range(c+1)]+[[0]*S]
    right[j[0]][j[1]]=1
    f=[[],[]]
    for jj in range(c):
        X=shift(right[jj],0,b+t)
        Y=shift(right[jj+1],t,b+t)
        Z=shift(right[-1][jj*t:(jj+1)*t],b,b+t)
        f[0].append(shift([x-y for x,y in zip(X,Y)],i,S+t))
        f[1].append(shift(Z,i,S+t))
    def whole(g):
        n=S+c*t
        return [sum(w[k-r*t] for r,w in enumerate(g) if 0<=k-r*t<len(w))
                for k in range(n)]
    for rank,g in enumerate(f):
        W=whole(g)
        if rank==0: assert not any(W[S:S+b])
        else: middle=W[S:S+b]
        row=W[:S]
        out=[row]
        for w in g:
            row=[x-y for x,y in zip(shift(row,-t,S),shift(w,-t,S))]
            out.append(row)
        if rank==0: full=out
    return sum(full,[])+middle


def primal_dual():
    positions=0
    for c in range(2,9):
        for A,B in ((1,1),(2,5),(5,2),(4,8),(8,3)):
            for a,b in ((A,B),(B,A+(B+2*A+c-2)//c)):
                s=a+b-1; t=(a+2*b+c-2)//c
                cols=[(j,k) for j in range(c+2)
                      for k in range(s if j==c+1 else b)]
                for i in range(a):
                    M=[target_stream(a,b,c,t,i,tag) for tag in cols]
                    for col,(j,k) in enumerate(cols):
                        for row,actual in enumerate(M[col]):
                            if row<(c+1)*s:
                                expected=(j==row//s and i+k==row%s)
                            else:
                                expected=(j==c+1 and i+k==row-(c+1)*s+a-1)
                            assert actual==expected
                            positions+=1
                    # Literal transpose is equivalent to reversing the shared
                    # left coefficient and exchanging full and middle.
                    for row,vec in enumerate(zip(*M)):
                        for col,(j,k) in enumerate(cols):
                            if row<(c+1)*s:
                                want=(j==row//s and
                                      (a-1-i)+row%s==a-1+k)
                            else:
                                want=(j==c+1 and
                                      (a-1-i)+(row-(c+1)*s)==k)
                            assert vec[col]==want
                            positions+=1
    return positions


def polydiv(N,D):
    N=N[:]
    Q=[0]*max(0,(len(N)-len(D)+1))
    for i in range(len(Q)-1,-1,-1):
        assert N[i+len(D)-1]%D[-1]==0
        q=Q[i]=N[i+len(D)-1]//D[-1]
        for j,v in enumerate(D):N[i+j]-=q*v
    assert not any(N)
    return Q


class Cyclo:
    def __init__(self,p,q):
        # Explicitly build (X^(pq)-1)(X-1), avoiding implicit indexing.
        x=[0]*(p*q+2)
        x[0],x[1],x[p*q],x[p*q+1]=1,-1,-1,1
        y=[0]*(p+q+1)
        y[0],y[p],y[q],y[p+q]=1,-1,-1,1
        self.f=polydiv(x,y)
        self.n=len(self.f)-1
        self.zero=(0,)*self.n
        self.one=(1,)+self.zero[1:]
        self.z=(0,1)+self.zero[2:]
        self.inv_monic=polydiv([self.f[0]-1]+self.f[1:],[-1,1])

    def mul(self,a,b):
        d=[0]*(2*self.n-1)
        for i,u in enumerate(a):
            if u:
                for j,v in enumerate(b):
                    if v: d[i+j]+=u*v
        for i in range(len(d)-1,self.n-1,-1):
            if d[i]:
                u=d[i]
                for j,v in enumerate(self.f):d[i-self.n+j]-=u*v
        return tuple(d[:self.n])

    def inverse_diff(self,i,j,pq):
        # (z^i-z^j)^-1 = z^-i (1-z^(j-i))^-1.
        zz=self.one
        for k in range((j-i)%pq):zz=self.mul(zz,self.z)
        w=self.zero
        for h in reversed(self.inv_monic):
            w=tuple(x+h*y for x,y in zip(self.mul(w,zz),self.one))
        for k in range((-i)%pq):w=self.mul(w,self.z)
        return w


def separator(m,p,q):
    K=Cyclo(p,q)
    def Ladd(*ps):
        d=defaultdict(lambda:K.zero)
        for p in ps:
            for i,v in p.items():d[i]=tuple(a+b for a,b in zip(d[i],v))
        return {i:v for i,v in d.items() if any(v)}
    def Lneg(p):return {i:tuple(-v for v in w) for i,w in p.items()}
    def Lmul(*ps):
        ans={0:K.one}
        for p in ps:
            terms=[]
            for i,v in ans.items():
                for j,w in p.items():terms.append({i+j:K.mul(v,w)})
            ans=Ladd(*terms)
        return ans
    nodes=[K.one]
    for _ in range(2*m-2):nodes.append(K.mul(nodes[-1],K.z))
    def basis(X,idx,total,shift=0):
        return Lmul(*(Lmul(Ladd(X,Lneg({shift:nodes[j]})),
                          {-shift:K.inverse_diff(idx,j,p*q)})
                          for j in range(total) if j!=idx))
    prod_count=0
    for i,j in product(range(len(nodes)),repeat=2):
        if i!=j:
            diff=tuple(u-v for u,v in zip(nodes[i],nodes[j]))
            assert K.mul(diff,K.inverse_diff(i,j,p*q))==K.one
            prod_count+=1
    table_A=[[basis({0:k},i,m) for i in range(m)] for k in nodes]
    table_B=[[[basis(Ladd({0:k},Lneg({0:nodes[g]})),j,m,1)
               for j in range(m)] for g in range(m)] for k in nodes]
    # Moving points decode after interpolation of all 2m-1 values.
    table_D=[[[basis({0:nodes[g],1:nodes[j]},k,2*m-1)
              for k in range(2*m-1)] for j in range(m)] for g in range(m)]
    checks=0
    for i,g,j in product(range(m),repeat=3):
        P=[Lmul(table_A[k][i],table_B[k][g][j]) for k in range(2*m-1)]
        for g2,j2 in product(range(m),repeat=2):
            Q=Ladd(*(Lmul(table_D[g2][j2][k],P[k]) for k in range(2*m-1)))
            # A same-left source also injects a one-step cross-group error
            # multiplied by epsilon^m. Include it and check that input poles
            # do not make the error survive.
            if g2==g: base=Q
            elif g2==(g-1)%m: base=Lmul({m:K.one},Q)
            else: base={}
            assert all(d>=0 for d in base)
            assert base.get(0,K.zero)==(K.one if i==g==g2 and j==j2 else K.zero)
            checks+=1
    return checks,prod_count


def bootstrap():
    f=lambda t:(3+3*t)/(5+3*t)
    low,high=F(720759,1000000),F(720760,1000000)
    assert f(low)>low and f(high)<high
    t=F(3,4)
    for i in range(8):
        s=f(t)
        assert low<s<t
        t=s
    return 8


def main():
    out={"quadric_symbolic_coefficients":symbolic(),
         "rounded_schedule_prefixes":schedules(),
         "unequal_full_and_mid_brent_positions":primal_dual(),
         "bootstrap_steps":bootstrap()}
    elems=[separator(2,3,5),separator(3,5,7)]
    out["cyclotomic_separator_brent_positions"]=sum(x for x,y in elems)
    out["cyclotomic_unit_difference_checks"]=sum(y for x,y in elems)
    print(json.dumps(out,sort_keys=True))


if __name__=="__main__":main()
