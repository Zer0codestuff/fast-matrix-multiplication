"""Linear covers of low-rank contraction loci from unique-match determinantal minors."""
import argparse,collections,functools,itertools,json,math,time
from fractions import Fraction as Q
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=55);p.add_argument('--prime',type=int,default=5);a=p.parse_args()
raw=[list(map(int,s.split()))for s in open('FMM-A841-ternary-atlas-free-rank13-input.txt')]
d,e,f,n=raw[0];T=raw[1:];assert len(T)==n
M=[[tuple(sum(t[i]*t[d+j]*t[d+e+k]for t in T)for k in range(f))for j in range(e)]for i in range(d)]
def prim(W):
 g=math.gcd(*W);return tuple(x//g for x in W) if next(x for x in W if x)>0 else tuple(-x//g for x in W)
F=sorted({prim(W)for V in M for W in V if any(W)});idx={v:i for i,v in enumerate(F)}
Z=[[idx[prim(W)]if any(W)else -1 for W in V]for V in M]
prime=a.prime
def norm(V):
 if not prime:
  z=next((x for x in V if x),0)
  return tuple(Q(x)/z for x in V)if z else tuple(Q(0)for _ in V)
 W=[x%prime for x in V]
 z=next((x for x in W if x),0);g=pow(z,-1,prime)if z else 0
 return tuple(x*g%prime for x in W)
def rem(x,B):
 Y=list(x)
 for k,v in B:
  if Y[k]:
   c=Y[k];Y=[(z-c*t)%prime if prime else z-c*t for z,t in zip(Y,v)]
 return tuple(Y)
def ins(B,V):
 v=norm(rem(V,B));i=next((i for i,x in enumerate(v)if x),None)
 if i is None:return B
 Q=[(j,rem(w,[(i,v)]))for j,w in B]+[(i,v)]
 return tuple(sorted(Q))
FP=[norm(v)for v in F]
deadline=time.monotonic()+a.seconds
out=[];determ=[]
for r in [2,3]:
 k=r+1;P=list(itertools.permutations(range(k)));C=set();all0=0
 for I in itertools.combinations(range(d),k):
  for J in itertools.combinations(range(e),k):
   sols=[]
   for pi in P:
    if all(Z[i][J[pi[h]]]>=0 for h,i in enumerate(I)):
     sols.append([Z[i][J[pi[h]]]for h,i in enumerate(I)])
     if len(sols)>1:break
   if len(sols)==1:
    all0+=1;V=frozenset(sols[0])
    if not any(not any(FP[j])for j in V):C.add(V)
 L=[]
 for C0 in sorted(C,key=lambda s:(len(s),tuple(sorted(s)))):
  if not any(x<=C0 for x in L):L.append(C0)
 print('rank',r,'linear entry forms',len(F),'unique-match minors',all0,'clauses',len(L),flush=True)
 seen=set();leaves=set();complete=True
 def rec(B):
  global complete
  if time.monotonic()>deadline or len(seen)>=400000:complete=False;return
  if B in seen:return
  seen.add(B)
  R0=[norm(rem(v,B)) for v in FP]
  fail=None
  for x in L:
   if any(not any(R0[j])for j in x):continue
   cand=set(R0[j]for j in x)
   if fail is None or len(cand)<len(fail):fail=cand
   if len(fail)==1:break
  if fail is None:leaves.add(B);return
  for v in sorted(fail):
   rec(ins(B,v))
   if not complete:return
 rec(())
 U=[]
 for Q0 in sorted(leaves,key=lambda q:(len(q),q)):
  if not any(all(not any(rem(v,Q0))for j,v in P0)for P0 in U):U.append(Q0)
 hist=collections.Counter(f-len(B)for B in U)
 print('linear cover leaves',len(leaves),'maximal',len(U),'dimension spectrum',dict(hist),'visited',len(seen),'complete',complete,flush=True)
 def kern(B):
  J={k for k,v in B};V=[]
  for i in range(f):
   if i in J:continue
   X=[0]*f;X[i]=1
   for k,v in B:X[k]=(-v[i])%prime if prime else -v[i]
   V.append(X)
  return V
 P0=[kern(B)for B in U]
 out.append(dict(rank=r,complete=complete,unique_match_minors=all0,clauses=[sorted(s)for s in L],
  states=len(seen),leaves=len(leaves),maximal=len(U),hist=hist,bases=P0))
with open(f'FMM-A843-scalar-lowrank-symbolic-cover-prime{prime}.json','x')as f0:
 json.dump(dict(matrix_dims=[d,e,f],prime=prime,forms=F,
 result=out),f0,separators=(',',':'),default=str);f0.write('\n')
