"""Search non-native merged quotient leaves, charging lost opposite-mode support exactly."""
import collections,itertools,json,time,sys
from functools import lru_cache
from fmm_a480_coupled_macro_heterogeneous_exterior import isom
from fmm_a478_coupled_macro_substitution_closure import rank, flat, compact
from fmm_a481_macro_one_block_flag_projection import change

D=json.load(open('FMM-A645-native-eight-from-complete-seven.json'));T=json.load(open(D['source']))['cores'][3]['canonical_slots']
def dep(X):
 if not X:return ((),(),())
 Z=list(zip(*X));out=[]
 for V in Z:
  B=[0]*(1<<len(V));Y=[]
  for t in range(1,len(B)):
   B[t]=B[t&(t-1)]^V[(t&-t).bit_length()-1]
   if not B[t]:Y.append(t)
  out.append(tuple(Y))
 return tuple(out)
def key(P):return tuple(tuple(sorted(a.bit_count()for a in x))for x in P)
def r0(M):
 d,Z=zip(*(compact(x) for x in zip(*M)))
 return flat(list(Z),list(d))
G=collections.defaultdict(list);opt=collections.Counter()
def canonical(Q):
 B=[]
 for p in sorted(Q,reverse=True):
  for b in B:
   if p>>(b.bit_length()-1)&1:p^=b
  if p:B.append(p);B.sort(reverse=True)
 for i in range(len(B)-1,-1,-1):
  for j in range(i):
   if B[j]>>(B[i].bit_length()-1)&1:B[j]^=B[i]
 return tuple(B)
def reduce(S):
 S=[t for t in S if all(t)]
 while True:
  found=False
  for i,t in enumerate(S):
   for j in range(i):
    u=S[j];diff=[x for x in range(3) if t[x]!=u[x]]
    if len(diff)>1:continue
    V=list(t)
    if diff:V[diff[0]]^=u[diff[0]]
    S=[p for k,p in enumerate(S) if k not in (i,j)]+([tuple(V)] if diff else [])
    found=True;break
   if found:break
  if not found:return tuple(sorted(S))
def flips(S):
 for i,t in enumerate(S):
  for j in range(i):
   u=S[j]
   for a in range(3):
    if t[a]!=u[a]:continue
    for p,q in (((a+1)%3,(a+2)%3),((a+2)%3,(a+1)%3)):
     A=list(t);B=list(u);A[p]^=u[p];B[q]^=t[q]
     Z=reduce([v for k,v in enumerate(S) if k not in (i,j)]+[tuple(A),tuple(B)])
     if len(Z)<len(S):yield Z,(i,j,a,p)
for I,F,E in D['records']:
 k=len(I)
 if k not in (5,6,7):continue
 M=[T[j]for j in I];P=dep(M);Q=G[k,key(P)]
 if not any(isom(P,A,k) is not None for A,_ in Q):Q.append((P,I))
print('BANK',sum(map(len,G.values())),flush=True)
@lru_cache(maxsize=50000)
def seen(S):
 k=len(S);P=dep(S)
 for Q,I in G.get((k,key(P)),()):
  A=isom(P,Q,k)
  if A is not None:return I,A
 return None
def scan(I,F,E):
 M=tuple(tuple(T[j])for j in I);rec=[]
 for a in range(3):
  C=[t[a] for t in M]
  P=set(C)
  for i,t in enumerate(M):
   for u in M[:i]:
    if any(t[b]==u[b]for b in range(3)if b!=a) and t[a]!=u[a]:P.add(t[a]^u[a])
  allC={0}
  for v in C:allC|={x^v for x in allC}
  Q={(u,)for u in P}
  if len(allC)<=64:
   for u in P:
    for v in allC-{0,u}:Q.add(canonical((u,v)))
  for W in sorted(Q,key=lambda W:(len(W),W)):
   S=tuple(tuple(change(x,W)if y==a else x for y,x in enumerate(t))for t in M)
   U=reduce(S);R0=r0(U)
   g=max((3 if b==1 else 4)*(F[b]-R0[b]) for b in range(3) if b!=a)
   if g<4 or g+(min(7,len(U))*4)<32:continue
   if len(U)<8:
    if g+len(U)*4<32:continue
    ans=seen(U)
    if ans: return dict(axis=a,kernel=W,gain=g,projected_modal=R0,projected_terms=U,known_leaf=ans,flip=None)
   else:
    for V,X in flips(U):
     if g+len(V)*4<32:continue
     ans=seen(V)
     if ans:return dict(axis=a,kernel=W,gain=g,projected_modal=R0,projected_terms=V,known_leaf=ans,flip=X)
 return None
OUT=[];hist=collections.Counter();cases=[(I,F,E)for I,F,E in D['records']if len(I)==8 and E[0]<32]
secs=float(sys.argv[1])if len(sys.argv)>1 else 50;start=time.monotonic();done=0
for I,F,E in cases:
 R=scan(I,F,E);done+=1
 if R is not None:OUT.append(dict(subset=I,old=E,result=R));hist[R['flip'] is None]+=1;print('CLOSED',I,R['gain'],R['known_leaf'][0],R['flip'],flush=True)
 if time.monotonic()-start>secs:break
print('TOTAL',done,len(cases),len(OUT),hist,flush=True)
with open('FMM-A649-native-eight-nonnative-support-quotients.json','x')as out:json.dump(dict(tested=done,total=len(cases),closed=OUT),out,indent=2);out.write('\n')
