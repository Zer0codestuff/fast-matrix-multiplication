"""Finite field stress for minimal-support Segre dependencies, not needed by dimensional proof."""
import itertools as it,json,random,collections as co
from pathlib import Path
from flint import nmod_mat

def pts(p,n):
 return [u for k in range(n)for w in it.product(range(p),repeat=n-k-1)for u in [(*(0,)*k,1,*w)]]
def rank(P,p):
 return nmod_mat([list(v)for v in P],p).rank()
def main():
 rr=random.Random(741591);out=[]
 for p,a,b in [(2,2,2),(3,2,2),(2,2,3),(3,2,3),(2,3,3),(3,3,3)]:
  X=pts(p,a);Y=pts(p,b);Z=list(it.product(X,Y))
  T=[tuple(x*y%p for x in A for y in B)for A,B in Z]
  for r in range(2,min(a,b)+1):
   if len(T)<100 or r==2:cases=it.combinations(range(len(T)),r);sampled=False
   else:cases=(sorted(rr.sample(range(len(T)),r))for _ in range(20000));sampled=True
   stats=co.Counter();n=0;examples={}
   for I in cases:
    W=[T[i]for i in I]
    if rank(W,p)!=r:continue
    n+=1
    x=rank([Z[i][0]for i in I],p);y=rank([Z[i][1]for i in I],p)
    def isone(coef):
       P0=[sum(z*v[k]for z,v in zip(coef,W))%p for k in range(a*b)]
       return rank([P0[b*j:b*(j+1)]for j in range(a)],p)==1
    good=[(1,*d)for d in it.product(range(1,p),repeat=r-1)if isone((1,*d))]
    if not good:continue
    assert x+y-r<=1
    if r==2:assert x==1 or y==1
    stats[x,y]+=1
    if (x,y)not in examples:
      examples[x,y]=dict(factors=[[list(u),list(v)]for i in I for u,v in [Z[i]]],weights=good[0])
   r0=dict(p=p,a=a,b=b,r=r,tested_independent=n,sampled=sampled,counts=[[list(k),v]for k,v in sorted(stats.items())],examples=[dict(ab=list(k),example=v)for k,v in sorted(examples.items())])
   print(r0['p'],r0['a'],r0['b'],r0['r'],r0['tested_independent'],r0['counts'])
   out.append(r0)
 with Path('FMM-A1589-F710-small-field-support-check-result.json').open('x')as file:json.dump(out,file,indent=2)
if __name__=='__main__':main()
