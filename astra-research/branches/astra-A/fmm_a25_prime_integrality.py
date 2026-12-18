"""Minimum number of nonintegral rank-one terms in each fixed-factor matrix slice."""
from fmm_a03_targeted_flips import *
from math import gcd,lcm

def primitive(v):
  Q=lcm(*(x.denominator for x in v));z=[int(x*Q) for x in v]
  g=gcd(*z)
  if next(x for x in z if x)<0:g=-g
  return tuple(x//g for x in z),F(g,Q)

def rank_parts(A,p,e):
  m=len(A);n=len(A[0])
  mod=p**e;B=[[x%mod for x in row] for row in A]
  a=0
  ranks=[]
  for s in range(e):
    while a<m and a<n:
      piv=next(((i,j) for i in range(a,m) for j in range(a,n) if B[i][j]%p),None)
      if piv is None:break
      i,j=piv;B[a],B[i]=B[i],B[a]
      for r in range(m):B[r][a],B[r][j]=B[r][j],B[r][a]
      u=pow(B[a][a],-1,mod)
      for r in range(a+1,m):
        c=B[r][a]*u%mod
        if c:
           for l in range(a,n):B[r][l]=(B[r][l]-c*B[a][l])%mod
      a+=1
    ranks.append(a)
    for i in range(a,m):
       for j in range(a,n):
          assert B[i][j]%p==0
          B[i][j]//=p
    mod//=p
  return ranks

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--prime',type=int,default=3);a=p.parse_args()
  shape,T=data(a.input)
  R=[];orig=Counter()
  for t in T:
     z=list(map(primitive,t));q=z[0][1]*z[1][1]*z[2][1];orig[q.denominator]+=1
     R.append((tuple(v for v,f in z),q))
  D=lcm(*orig);e=0
  dd=D
  while dd%a.prime==0:e+=1;dd//=a.prime
  assert dd==1 and e>=1
  G=[]
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3;n,m=len(T[0][i]),len(T[0][j])
     groups=defaultdict(list)
     for r,(v,q) in enumerate(R):groups[v[k]].append(r)
     for _,rr in groups.items():
        w=sum(R[j][1].denominator!=1 for j in rr)
        if not w or len(rr)<2:continue
        cap=[[0]*m for j in range(n)]
        for t in rr:
           v,x=R[t];f=int(x*D)
           for i0,b in enumerate(v[i]):
              if not b:continue
              for j0,c in enumerate(v[j]):
                 if c:cap[i0][j0]+=b*c*f
        profile=rank_parts(cap,a.prime,e)
        if profile[-1]<w:
          G.append(dict(mode=k,ids=rr,old_nonintegral=w,min_nonintegral=profile[-1],prefix_valuation=profile))
  result=dict(format=shape,rank=len(T),prime=a.prime,denominator_invariant=orig,
              candidate_groups=G,scope='Blockwise optimum by local Smith invariants, not global orbit integrality.')
  with a.out.open('x') as q:json.dump(result,q,indent=2);q.write('\n')
  print(result)
if __name__=='__main__':main()
