"""Constrained mod-4 lifts retaining exact products shared by a native 314 seed."""
from fmm_a122_min_even_support import *
from math import prod
from collections import deque
from itertools import product

def bit_product(t):
    return tuple(tuple(int(x.numerator%2) for x in v) for v in t)

class Lift:
 def __init__(self,B0,Z,sh):
    self.B=B0;self.N=Z;self.sh=sh
    self.J=JData(B0,sh);self.d=self.J.D;self.full=(1<<len(B0))-1
    R=defaultdict(deque)
    for i,t in enumerate(Z):R[bit_product(t)].append(i)
    self.map={}
    for i,t in enumerate(B0):
        k=bit_product(t)
        if R[k]:self.map[i]=R[k].popleft()
    self.base=[tuple(tuple(int(x) for x in z) for z in Z[self.map[i]]) if i in self.map else bit_product(t) for i,t in enumerate(B0)]
    self.E=[0]*self.J.eq_count()
    for r,t in enumerate(self.base):
        P=[[(i,x) for i,x in enumerate(v) if x] for v in t]
        for (i,u),(j,v),(k,w) in product(*P):
            e=(i*self.d[1]+j)*self.d[2]+k;self.E[e]-=u*v*w
    n,m,p=sh
    for i,j,k in product(range(n),range(m),range(p)):
       ab=i*m+j;bc=j*p+k;ca=k*n+i;self.E[(ab*self.d[1]+bc)*self.d[2]+ca]+=1
    assert all(v%2==0 for v in self.E)
    self.E=[v//2%2 for v in self.E]
 def row(self,e,allow,restrict=True):
    D=self.d;a,b=divmod(e,D[1]*D[2]);b,c=divmod(b,D[2])
    J=[self.J.bits[0][a],self.J.bits[1][b],self.J.bits[2][c]]
    out=self.E[e];terms=0
    for k,i in enumerate((a,b,c)):
       u=J[(k+1)%3]&J[(k+2)%3]&allow
       if not restrict:
          terms|=u
       else:
          base=self.J.off[k]+i+1
          while u:
             w=u&-u;u^=w;r=w.bit_length()-1
             out|=1<<(base+D[k]*r)
    return out if restrict else terms
 def solve(self,frozen,limit=1):
    allow=self.full
    for i in frozen:allow^=1<<i
    B={};cuts=[]
    for e in range(self.J.eq_count()):
        u=self.row(e,allow)
        if not u:continue
        v=1<<e
        while u>1:
           j=((u&~1)&-(u&~1)).bit_length()-1
           if j not in B:B[j]=(u,v);break
           a,b=B[j];u^=a;v^=b
        else:
           if u==1:
                eq=list(unpack(v));x=0;r=0
                for e0 in eq:
                    x^=self.row(e0,allow);r^=self.E[e0]
                assert x==1 and r==1
                S=0
                # On frozen terms use full coordinate masks, not term-pair masks:
                # a slot can have different affected coefficient positions.
                for e0 in eq:S^=self.row(e0,self.full^allow)&~1
                V=set()
                for h in unpack(S):
                   z=h-1
                   k=next(i for i in (0,1,2) if z<self.J.off[i]+self.J.R*self.d[i])
                   V.add((z-self.J.off[k])//self.d[k])
                assert V<=set(frozen) and V
                cuts.append((sorted(V),eq,S.bit_count()))
                if len(cuts)>=limit:break
    if cuts:return None,cuts
    s=1
    for i,(v,w) in sorted(B.items(),reverse=True):s|=((v&s).bit_count()%2)<<i
    assert all((self.row(e,allow)&s).bit_count()%2==0 for e in range(self.J.eq_count()))
    return s,[]
 def materialize(self,V):
    R=[[list(w) for w in t] for t in self.base]
    r=0
    for i in (0,1,2):
       for j in range(len(self.base)):
          for k in range(self.d[i]):
             R[j][i][k]=(R[j][i][k]+2*((V>>(self.J.off[i]+j*self.d[i]+k+1))&1))%4
    return R
def main():
  import sys
  native,src,out=map(Path,sys.argv[1:4]);sh,T=data(src);h,Z=data(native);assert h==sh
  N=Lift(T,Z,sh);F0=set(N.map);chosen=[];R=[];t=time.monotonic();start=True
  while len(chosen)<15 and time.monotonic()-t<68:
     a,B=N.solve(F0,24 if start else 3);start=False
     if a is not None:
         print('feasible',len(chosen),flush=True);break
     P=Counter(i for v,_,_ in B for i in v)
     pick=max(P,key=lambda i:(P[i],-i))
     R.append(dict(frozen=len(F0),cut_count=len(B),cuts=[dict(conflicting_frozen_slots=v,brent_rows=eq,dimension=d) for v,eq,d in B],
                  relaxed_slot=pick))
     F0.remove(pick);chosen.append(pick)
     print('frozen cut',len(F0)+1,'smallest',min(len(v) for v,_,_ in B),'relax',pick,flush=True)
  else:a=None
  O=dict(format=sh,binary_rank=len(T),native_rank=len(Z),shared_terms=len(N.map),matched_indices=N.map,
     ledger=R,relaxed_slots=chosen,found_mod4=a is not None,verified_constraints=len(N.E))
  if a is not None:O['explicit_mod4']=N.materialize(a)
  with out.open('x') as q:json.dump(O,q,indent=2);q.write('\n')
if __name__=='__main__':main()
