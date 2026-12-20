"""One exact raw-basis exchange, prioritizing genuine 2-adic poles and second-axis group reductions."""
import argparse,collections,functools,itertools,json,math,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--seed-limit',type=int,default=20);a=p.parse_args()
N='FMM-A675-native-signed-aligned-full-313-exact.json'
O=json.load(open(N));D=[49,63,63]
T=list(zip(*(list(map(tuple,O[k]))for k in 'uvw')));assert len(T)==313
truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
def expand(T):
 A=collections.Counter()
 for V in T:
  X=[[(i,x)for i,x in enumerate(v)if x]for v in V]
  for (i,u),(j,v),(k,w) in itertools.product(*X):A[i,j,k]+=u*v*w
 return {k:x for k,x in A.items()if x}
def normal(V):
 m=math.lcm(*(Q(x).denominator for x in V))
 A=tuple(int(x*m)for x in V)
 g=math.gcd(*A)
 if not g:return A,Q(0)
 if next(x for x in A if x)<0:g=-g
 return tuple(x//g for x in A),Q(g,m)
def v2(v):
 n,d=v.numerator,v.denominator
 return (abs(n)&-abs(n)).bit_length()-(d&-d).bit_length()
def rowminus(U,V,s):return tuple(x-s*y for x,y in zip(U,V))
def matrix_group(T,H,k,a):
 i,j=[x for x in range(3)if x!=k]
 Q0=[]
 X=sp.zeros(D[i],D[j])
 for h,V,S in H:
  X+=sp.Rational(S)*sp.Matrix(T[h][i])*sp.Matrix(T[h][j]).T
 q=X.rank()
 if q>=len(H):return None
 B=sp.Matrix.hstack(*X.columnspace());C=B.gauss_jordan_solve(X)[0]
 W=[]
 for h in range(q):
  Z=[None]*3;Z[k]=a;Z[i]=list(map(Q,B[:,h]));Z[j]=list(map(Q,C[h,:]));W.append(Z)
 return W
def fix_groups(T,affected):
 stats=0
 for k in range(3):
  S=collections.defaultdict(list)
  for h,W in enumerate(T):
   z,v=normal(W[k]);S[z].append((h,z,v))
  for z,L in S.items():
   if len(L)<2 or not any(h in affected for h,x,v in L):continue
   stats+=1
   U=matrix_group(T,L,k,z)
   if U is not None:
    H={h for h,z,c in L}
    return [V for h,V in enumerate(T)if h not in H]+U,stats,dict(mode=k,slots=sorted(H),replacement=len(U))
 return None,stats,None
F=[]
for k in range(3):
 G=json.load(open(f'FMM-A860-raw-span-two-adic-lifts-free{k}.json'))
 for i,T0 in enumerate(G['exact']):
  c=[Q(x)for x in T0['coords']]
  for j,x in enumerate(c):
   if x:F.append((v2(x),sum(bool(y)for y in c),k,i,j,T0,c))
F.sort(key=lambda t:(-t[0],-t[1],t[2],t[3],t[4]))
print('exact candidate basis exchanges',len(F),'even pivots',sum(r[0]>0 for r in F),flush=True)
rng=set();stats=collections.Counter();out=[];t0=time.monotonic();found=None
for va,w,k,n,j,R,C in F:
 if time.monotonic()-t0>=a.seconds:break
 i0,i1=[x for x in range(3)if x!=k]
 W=T.copy();T0=list(T[j]);x=C[j]
 T0[i0]=tuple(R['u']);T0[i1]=tuple(R['v']);T0[k]=tuple(Q(y)/x for y in T[j][k]);W[j]=tuple(T0)
 S=[h for h,c in enumerate(C)if c and h!=j]
 for h in S:
  T1=list(T[h]);T1[k]=rowminus(T1[k],T[j][k],C[h]/x);W[h]=tuple(T1)
 A0=set(S+[j]);n1=[h for h in A0 if not any(W[h][k])]
 pole=0;debt=0
 for h in A0:
  q=math.prod(normal(V)[1]for V in W[h])
  if q and v2(q)<0:pole+=1;debt-=v2(q)
 stats['tested']+=1
 if pole:stats['genuine_2_pole']+=1
 if n1:
  TT=[V for h,V in enumerate(W)if h not in n1];branch=dict(zero=n1)
 else:
  TT,z,branch=fix_groups(W,A0);stats['new_groups_checked']+=z
 if TT is not None:
  assert len(TT)<=312 and expand(TT)==truth
  found=f'FMM-A862-779-exact-Q-rank{len(TT)}.json'
  with open(found,'x')as file:
   json.dump(dict(n=O['n'],m=len(TT),**{s:[[str(x)for x in v]for v in V]for s,V in zip('uvw',zip(*TT))}),file,separators=(',',':'));file.write('\n')
  print('VERIFIED',found,k,j,n,'branch',branch,flush=True);break
 K=(k,tuple(sorted(A0)),pole,debt)
 if not pole or K in rng or len(out)>=a.seed_limit:continue
 rng.add(K);assert expand(W)==truth
 path=f'FMM-A862-rational-2-pole-seed-{len(out)}.json'
 with open(path,'x')as f:
  json.dump(dict(n=O['n'],m=len(W),**{s:[[str(x)for x in v]for v in V]for s,V in zip('uvw',zip(*W))}),f,separators=(',',':'));f.write('\n')
 out.append(dict(path=path,free_axis=k,new_atom=n,pivot=j,support=sorted(A0),pole_count=pole,debt=debt))
print('RESULT',dict(stats),'saved exact pole seeds',len(out),'12? rank witness',found,flush=True)
with open('FMM-A862-even-pivot-rational-seed-exchanges.json','x')as f:
 json.dump(dict(counts=stats,seeds=out,full_rank312=found,completed_candidates=stats['tested']==len(F)),f,indent=2);f.write('\n')
