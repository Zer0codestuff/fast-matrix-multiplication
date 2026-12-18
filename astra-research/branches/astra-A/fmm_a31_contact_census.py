"""Find new exact projected directions admissible in a locally optimal 3-adic basis."""
from fmm_a26_integral_smith_basis import *
from fmm_a28_neighbor_smith import fresh,candidates

def v3(a):
    if not a:return 10**4
    a=abs(a);j=0
    while a%3==0:j+=1;a//=3
    return j

def block(T,k,ids,side):
   i,j=(k+1)%3,(k+2)%3;n,m=len(T[ids[0]][i]),len(T[ids[0]][j])
   C=[primitive(T[u][k]) for u in ids];assert all(x[0]==C[0][0] for x in C)
   M=[[F(0)]*m for j0 in range(n)]
   for t,(_,q) in zip(ids,C):
      B,Z=T[t][i],T[t][j]
      for r,b in enumerate(B):
        if not b:continue
        for s,c in enumerate(Z):
          if c:M[r][s]+=q*b*c
   if side==j:M=list(map(list,zip(*M)))
   d=lcm(*(x.denominator for v in M for x in v))
   S=[[int(x*d) for x in w] for w in M]
   g,B,C=smith(S); assert len(g)==len(ids)
   e=[]
   for w in g:
      y=F(w,d);e.append(v3(y.numerator)-v3(y.denominator))
   return e,B,C,d,g

def coord(B,t):
   L=model([tuple(map(F,v)) for v in B]+[tuple(-F(x) for x in t)])
   if not L:return
   assert len(L)==1 and L[0][-1]
   S=[x/L[0][-1] for x in L[0][:-1]]
   assert all(x.denominator==1 for x in S)
   assert mix([tuple(map(F,v)) for v in B],S)==tuple(t)
   return tuple(map(int,S))

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=65);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  Z=[list(map(primitive,t)) for t in T]; R=fresh(T)
  D=[defaultdict(list) for _ in range(3)]
  for i,t in enumerate(Z):
    for k in range(3):D[k][t[k][0]].append(i)
  rows=[];stats=Counter()
  for k in range(3):
    i,j=(k+1)%3,(k+2)%3
    for z,ids in D[k].items():
      if len(ids)<2:continue
      for side in (i,j):
         e,B,C,d,g=block(T,k,ids,side)
         bm=[[x%P for x in b] for b in B];mask=gm(B)
         old={Z[i0][side][0] for i0 in ids}
         for b,J in D[side].items():
            if b in old or not any(i0 not in ids for i0 in J):continue
            if sm(b)&mask!=sm(b):continue
            if not model(bm+[[(-x)%P for x in b]],True,False):continue
            w=coord(B,b)
            if w is None:continue
            p0=max(x-v3(u) for x,u in zip(e,w))
            possible=[a0 for a0,x in enumerate(e) if x==p0]
            unit=any(v3(w[t])==0 for t in possible)
            stats['exact_span_hits']+=1
            if not unit:continue
            stats['smith_optimal_novel_contacts']+=1
            other=[r for r in J if r not in ids]
            rows.append(dict(mode=k,side=side,group=ids,external_terms=other,direction=list(b),smith_exponents=e,
                        coordinate=list(w),assignment=possible,contact_exponent=p0,
                        fractional_external=sum(bool(R[r]) for r in other),
                        group_fractional=sum(bool(R[r]) for r in ids)))
         assert time.monotonic()-start<a.seconds
  report=dict(format=shape,rank=len(T),stats=stats,smith_optimal_contacts=rows)
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(stats)
if __name__=='__main__':main()
