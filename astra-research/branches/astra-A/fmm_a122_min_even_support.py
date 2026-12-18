"""Rigorous minimum number of even-coordinate insertions for a binary rank-313 lift."""
from fmm_a01_extract import *
from random import Random
import heapq

class JData:
 def __init__(self,T,sh):
    self.T=T;self.sh=sh;self.R=len(T);self.D=[sh[k]*sh[(k+1)%3] for k in range(3)]
    d=self.D;A=[[0]*i for i in d];self.bits=A
    self.off=[0,self.R*d[0],self.R*(d[0]+d[1])]
    for k in range(3):
        for r,t in enumerate(T):
            for i,z in enumerate(t[k]):
                assert z.denominator%2
                if z.numerator%2:A[k][i]|=1<<r
 def components(self,e):
    n,m,p=self.sh;D=self.D
    a,b=divmod(e,D[1]*D[2]);b,c=divmod(b,D[2])
    J=[self.bits[0][a],self.bits[1][b],self.bits[2][c]]
    C=J[0]&J[1]&J[2]
    want=int(a%m==b//p and b%p==c//n and c%n==a//m)
    assert (C.bit_count()-want)%2==0
    rhs=((C.bit_count()-want)//2)%2
    P=[0,0]
    for k,h in enumerate((a,b,c)):
        i,j=(k+1)%3,(k+2)%3
        U=J[i]&J[j]
        while U:
           w=U&-U;U^=w;r=w.bit_length()-1
           P[bool(J[k]&w)]|=1<<(self.off[k]+self.D[k]*r+h)
    # RHS encoded in bit0; all old-support coordinates shifted by one.
    return (P[1]<<1)|rhs,P[0]
 def eq_count(self):return self.D[0]*self.D[1]*self.D[2]

def unpack(x):
    while x:
        w=x&-x;x^=w;yield w.bit_length()-1
def stream(J,cap=3000):
    R={};H=[];memo=set();s=0;rank=0
    for e in range(J.eq_count()):
        a,b=J.components(e)
        if not (a|b):continue
        x=1<<e
        while a>1:
           z=a&~1;w=z&-z;i=w.bit_length()-1
           if i not in R:R[i]=(a,b,x);rank+=1;break
           q,r,p=R[i];a^=q;b^=r;x^=p
        else:
           if a==1:
              s+=1;assert b
              n=b.bit_count()
              if b in memo:continue
              if len(H)>=cap and -H[0][0]<n:continue
              if len(H)>=cap:
                 *_,old,_=heapq.heappop(H);memo.remove(old)
              heapq.heappush(H,(-n,s,b,x));memo.add(b)
    return R,s,sorted((-n,b,x) for n,i,b,x in H)
def packing(C,runs=90):
    rng=Random(55019);best=[]
    def select(X):
       v=0;U=[]
       for q in X:
           if q[1]&v:continue
           U.append(q);v|=q[1]
       return U
    for j in range(runs):
       if j==0:X=C
       else:X=sorted(C,key=lambda q:q[0]*(1+0.9*rng.random()))
       W=select(X)
       if len(W)>len(best):best=W
    return best
def main():
  import sys
  src,out=map(Path,sys.argv[1:]);sh,T=data(src);J=JData(T,sh)
  R,count,C=stream(J);best=packing(C);rows=[];old=0
  for n,b,x in best:
      assert not old&b;old|=b;w=0;v=0;eq=list(unpack(x))
      for i in eq:
         z,y=J.components(i);w^=z;v^=y
      assert w==1 and v==b
      rows.append(dict(equations=eq,even_positions=list(unpack(b)),support=n))
  evens=sum(x.denominator%2==1 and x.numerator%2==0 and x.numerator*pow(x.denominator,-1,4)%4==2 for t in T for v in t for x in v)
  out0=dict(format=sh,rank=len(T),odd_pivot_rank=len(R),odd_only_conflicts=count,stored_constraints=len(C),
      disjoint_support_packing=len(best),certificates=rows,concrete_even_mod4_count_in_source=evens,
      scope='Every integer lift of the same binary support must use at least one coefficient =2 mod4 in each pairwise disjoint missing-coordinate support.')
  with out.open('x') as q:json.dump(out0,q,indent=2);q.write('\n')
  print({k:v if k!='certificates' else [u['support'] for u in v] for k,v in out0.items()},flush=True)
if __name__=='__main__':main()
