"""Global flip lower bound from exact zero-sum principal-part packets."""
from fmm_a29_principal_parts import *
from functools import lru_cache

class Span3:
 def __init__(self):self.G={};self.K=[]
 def reduce(self,A,B):
    A={i:x%3 for i,x in A.items() if x%3};B=dict(B)
    for i,(V,W) in self.G.items():
      c=A.get(i)
      if c:addmap(A,V,-c,3);addmap(B,W,-c,3)
    return A,B
 def add(self,Z,j):
    A,B=self.reduce(Z,{j:1})
    if not A:self.K.append(B);return
    p=min(A);s=pow(A[p],-1,3)
    self.G[p]=({i:v*s%3 for i,v in A.items()},{i:v*s%3 for i,v in B.items()})
 def solve(self,Y):
    A,B=self.reduce(Y,{})
    return None if A else {j:-x%3 for j,x in B.items()}

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  a=p.parse_args();sh,T=data(a.input);m,n,p0=sh;lim=(m*n,n*p0,p0*m)
  D=[list(map(primitive,t)) for t in T]
  Q=[x[0][1]*x[1][1]*x[2][1] for x in D]
  P2=[i for i,x in enumerate(Q) if x.denominator==9]
  P1=[i for i,x in enumerate(Q) if x.denominator==3]
  assert all(q.denominator in (1,3,9) for q in Q)
  S0={i:{j:c*int(Q[i]*9) for j,c in flat([t[0] for t in D[i]],lim).items()} for i in P2}
  S1={i:{j:c*int(Q[i]*3) for j,c in flat([t[0] for t in D[i]],lim).items()} for i in P1}
  W=Span3()
  for i,t in S1.items():W.add(t,i)
  assert len(W.K)<14
  maskidx={i:j for j,i in enumerate(P2+P1)}
  masks=set();olds=0;bad=0
  # Gray traversal keeps the exact integer carry for the pole-order-2 block.
  z={};prev=0;K=W.K
  for s in range(2**len(P2)):
     g=s^(s>>1)
     if s:
        w=g^prev;b=(w&-w).bit_length()-1
        addmap(z,S0[P2[b]],1 if g&w else -1)
     prev=g
     if any(v%3 for v in z.values()):continue
     olds+=1
     Y={i:(-v//3)%3 for i,v in z.items() if v%9}
     u=W.solve(Y)
     if u is None:bad+=1;continue
     for c in product(range(3),repeat=len(K)):
       x=u.copy()
       for w,t in zip(K,c):
          if t:addmap(x,w,t,3)
       if any(v!=1 for v in x.values()):continue
       r=g
       for j in x:r|=1<<maskidx[j]
       if r:masks.add(r)
  allmask=(1<<len(maskidx))-1
  assert allmask in masks
  idx=P2+P1
  def terms(m):return [j for i,j in enumerate(idx) if (m>>i)&1]
  cs=Counter(m.bit_count() for m in masks)
  if min(cs)<2:raise ValueError('single fractional term integral')
  U=defaultdict(list);pair_penalty=0
  for g in masks:
     v=terms(g);n=g.bit_count()
     penalty=0
     if n==2 and all(D[v[0]][k][0]!=D[v[1]][k][0] for k in range(3)):
        penalty=1;pair_penalty+=1
     w=g
     while w:
        b=w&-w;w^=b;U[b].append((n-1+penalty,g,penalty))
  best_choices={}
  @lru_cache(None)
  def opt(x):
     if not x:return 0
     out=10000;r=0;pr=0
     for f,g,p in U[x&-x]:
        if (x&g)!=g:continue
        v=f+opt(x^g)
        if v<out:out,r,pr=v,g,p
     best_choices[x]=(r,pr);return out
  L=opt(allmask);m=allmask;picks=[]
  while m:
     r,extra=best_choices[m];assert r
     ids=terms(r)
     z={}
     for i in ids:
        if i in S0:addmap(z,S0[i],1,9)
        else:addmap(z,S1[i],3,9)
     assert not z
     picks.append(dict(ids=ids,dirty_size=len(ids),helper_floor=extra));m^=r
  report=dict(format=sh,rank=len(T),dirty=len(idx),pole2=len(P2),pole1=len(P1),pole1_quotient_rank=len(W.G),pole1_binary_nullity=len(K),
    binary_pole2_closures=olds,nonliftable_target_carries=bad,all_zero_sum_block_size_counts=cs,num_pairs_needing_integral_helper=pair_penalty,
    lower_bound_on_elementary_flips_to_termwise_3_integrality=L,optimal_relaxed_partition=picks,
    all_zero_sum_blocks=[terms(g) for g in sorted(masks)])
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print({k:v for k,v in report.items() if k!='all_zero_sum_blocks'})
if __name__=='__main__':main()
