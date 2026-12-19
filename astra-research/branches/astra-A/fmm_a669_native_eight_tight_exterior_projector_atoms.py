"""Exact self-projector screen for tight charged exterior witnesses."""
import json,itertools,collections,time
from fmm_a668_native_eight_retracted_tight_grades import C,T0,makemacro,compute,tword,kword,add,rem,rank,xi,xsum,basis,kernel
Q=json.load(open('FMM-A663-native-eight-retracted-exterior-input.json'));E=json.load(open('FMM-A667-native-eight-retracted-exterior-raw-audit.json'))
O={tuple(r)for r in E['unresolved']};R={}
for l in open('FMM-A663-native-eight-retracted-exterior-search-CORRECTED.log'):
 if not l.startswith('BEST '):continue
 i,k,g,a,c,p,r,s,*H=map(int,l.split()[1:])
 if s==0 and c in (3,4) and any(tuple(x)in O for x,q in C[i]['members']):
  w=(k,g,a,c,p,r,tuple(H))
  if w not in R.setdefault(i,[]):R[i].append(w)
def solve(B,u):
 q=0
 while u:
  j=u.bit_length()-1
  if j not in B:return None
  z,w=B[j];u^=z;q^=w
 return q
def affine(A,b):
 E={};K=[]
 for j,c in enumerate(A):
  v=add(E,c,1<<j)
  if v is not None:K.append(v)
 y=solve(E,b)
 if y is None:return [],0
 return [y]+K,1<<len(K)
def perms(c,p):
 X=[x for x in range(1<<c)if x.bit_count()==p];Y=[x for x in range(1<<c)if x.bit_count()==p+1];J={y:j for j,y in enumerate(Y)}
 return X,Y,J
def board(T,d,e,c,p):
 X,Y,J=perms(c,p);F=[0]*(d*len(X))
 for a,b,w in T:
  for i,q in enumerate(X):
   for j in xi(b&~q):
    for k in xi(a):F[i*d+k]^=w<<(e*J[q|(1<<j)])
 G={}
 for j in range(e*len(Y)):
  add(G,sum(((x>>j)&1)<<i for i,x in enumerate(F)),1<<j)
 return G,X,Y,J
def candidate(T,di,dj,c,p,r,raw,deadline):
 A,_,_=compute(T,di,dj,p,r,0,deadline,c)
 B,_,_=compute([(y,b,x)for x,b,y in T],dj,di,c-1-p,r,0,deadline,c)
 def score(X,Y):return sum(1<<len(X[b])for b in X if Y[b] and X[b])
 if score(A,B)<score(B,A):
  A,B=B,A;di,dj=dj,di;p=c-1-p;T=[(y,b,x)for x,b,y in T];raw=[(y,b,x)for x,b,y in raw]
 G,X,Y,J=board(T,di,dj,c,p);assert len(G)==r
 E=0
 for a,b,w in T:E^=tword(a,b,w,di,dj,c)
 Y0={}
 for u,b,w in raw:
  for k in xi(b):Y0[k]=Y0.get(k,0)^kword(w,u,di)
 K={};V={};tested=0;good=0;t=time.monotonic();state='COMPLETE'
 for b in sorted(B):
  if not A[b]or not B[b]:continue
  rows=[sum(1<<J[q|(1<<j)]for j in xi(b&~q))for q in X]
  P0={};P1=[]
  for w in rows:
   if add(P0,w,1<<len(P1)) is None:P1.append(w)
  O=[solve(P0,w)for w in rows];assert None not in O
  m=len(P1);assert m in (2,3)
  Lev=[]
  for u in B[b]:
   Z=[solve(G,sum(u<<(di*q)for q,k in enumerate(O)if k>>j&1))for j in range(m)]
   assert None not in Z
   Lev.append(Z)
  R=[[sum(w<<(dj*j)for j in xi(y))for y in P1]for w in A[b]]
  C1=[0]*m
  for s in range(1,1<<len(B[b])):
   j=(s&-s).bit_length()-1;x=s^(s>>1);u=xsum(x,B[b]);tested+=1
   for j0 in range(m):C1[j0]^=Lev[j][j0]
   Forms=[sum(((a&q).bit_count()%2)<<(m*i+j)for i,a in enumerate(y)for j,q in enumerate(C1))for y in R]
   st,count=affine(Forms,sum(1<<((m+1)*i)for i in range(m)))
   if count:
    good+=count
    for z in st:
     w=xsum(z,A[b]);add(K,tword(u,b,w,di,dj,c));add(V,kword(w,u,di))
   if (tested&4095)==0:
    if not rem(K,E) and all(not rem(V,v)for v in Y0.values()):
     return dict(state='SPAN_BARRIER',tested=tested,actual_candidates_lower=good,tri_rank=len(K),pair_rank=len(V),closed=False)
    if time.monotonic()>deadline:
     return dict(state='CAP',tested=tested,actual_candidates_lower=good,tri_rank=len(K),pair_rank=len(V),closed=False)
 q0=bool(rem(K,E));miss=sum(bool(rem(V,v))for v in Y0.values())
 return dict(state=state,tested=tested,actual_candidates=good,tri_rank=len(K),pair_rank=len(V),projected_miss=q0,raw_pair_misses=miss,closed=q0 or bool(miss))
if __name__=='__main__':
 D=[]
 for i,X in sorted(R.items()):
  for k,g,a,c,p,r,J in X[:5]:
   X=Q[k];M=X['terms'];D0=X['dims'];S=[i for i in range(3)if i!=a];da,dc=[D0[i]for i in S]
   cut=lambda x:sum(((x&q).bit_count()%2)<<j for j,q in enumerate(J))
   T=[(v[S[0]],cut(v[a]),v[S[1]])for v in M];raw=[(v[S[0]],v[a],v[S[1]])for v in M]
   W=candidate(T,da,dc,c,p,r,raw,time.monotonic()+22)
   print(i,k,g,a,c,p,r,W,flush=True)
   D.append(dict(case=i,k=k,gain=g,axis=a,compressed=c,exterior=p,exact_rank=r,projection=J,**W))
   if W['closed']:break
 with open('FMM-A669-native-eight-tight-exterior-projector-atoms.json','x')as f:json.dump(D,f,indent=2);f.write('\n')
