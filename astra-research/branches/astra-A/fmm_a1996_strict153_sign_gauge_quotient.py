"""Exact character-space quotient of all sign lifts of the new binary 153 seed."""
from pathlib import Path
import collections as co,itertools as it,json
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,pattern
from fmm_a1984_KauersWood_667_restriction import verify
def factor(p,t,i):return 6*p[i//6]+p[i%6] if t else i
def main():
 P='FMM-A1993-KW-153-fixed-support-lift-result-TERNARY-EXACT-0.json'
 U=json.load(open(P));F=[[U[w][q]for w in 'uvw']for q in range(153)]
 ix=[[[i for i,z in enumerate(v)if z]for v in t]for t in F]
 N={};variables=[]
 for q,t in enumerate(ix):
  for h,ids in enumerate(t):
   for j,i in enumerate(ids):
    if not(j==0 and h in (0,1)):N[q,h,i]=1<<len(variables);variables.append((q,h,i))
 x=[0]*46656;target=dict.fromkeys(((6*i+j)*36+(6*j+k))*36+(6*k+i)for i,j,k in it.product(range(6),repeat=3))
 for q,t in enumerate(ix):
  for a,b,c in it.product(*t):
   x[(36*a+b)*36+c]^=N.get((q,0,a),0)^N.get((q,1,b),0)^N.get((q,2,c),0)
 E={}
 for m in x:
  while m:
   i=m.bit_length()-1
   if i not in E:E[i]=m;break
   m^=E[i]
 free=sorted(set(range(len(variables)))-set(E));B=[]
 for j in free:
  s=1<<j
  for i,t in sorted(E.items()):
   if (t&s).bit_count()%2:s|=1<<i
  assert all(not(t&s).bit_count()%2 for t in x)
  B.append(s)
 def insert(D,x):
  while x:
   i=x.bit_length()-1
   if i not in D:D[i]=x;return True
   x^=D[i]
  return False
 D={}
 for g in range(18):
  flip=lambda h,i:int(g in (6*h+i//6,6*((h+1)%3)+i%6))
  z=0
  for q,h,i in variables:
   base=flip(h,i)
   if h<2:base^=flip(h,ix[q][h][0])
   else:base^=flip(0,ix[q][0][0])^flip(1,ix[q][1][0])
   if base:z^=N[q,h,i]
  assert all(not(t&z).bit_count()%2 for t in x)
  insert(D,z)
 g0=len(D);Q=[];buckets=[]
 for t in B:
  if insert(D,t):Q.append(t)
 assert len(Q)==len(free)-g0
 for h in range(3):
  C=co.defaultdict(list)
  for q,t in enumerate(ix):C[tuple(t[h])].append(q)
  buckets.append([A for A in C.values()if len(A)>=2])
 tests=[]
 for h in range(3):
  for A in buckets[h]:
   for i,j in it.combinations(A,2):
    K=ix[i][h];w=[]
    for k in K[1:]:
     x0=N.get((i,h,k),0)^N.get((j,h,k),0)^N.get((i,h,K[0]),0)^N.get((j,h,K[0]),0)
     s=int(F[i][h][k]*F[j][h][k]*F[i][h][K[0]]*F[j][h][K[0]]<0)
     w.append((sum(((x0&z).bit_count()%2)<<j0 for j0,z in enumerate(Q)),s))
    tests.append((h,i,j,w))
 S=[]
 for t in range(1<<len(Q)):
  c=[0]*153;l=[0,0,0]
  for h,i,j,W in tests:
   if any((w&t).bit_count()%2!=s for w,s in W):continue
   c[i]|=1<<h;c[j]|=1<<h;l[h]+=1
  S.append((sum(v.bit_count()>=2 for v in c),sum(l),tuple(l),t))
 score=sorted(S,reverse=True);saved=[]
 for k,(contacts,total,L,t)in enumerate(score[:16]):
  w=0
  for i in inds(t):w^=Q[i]
  T=[[v.copy()for v in f]for f in F]
  for k0 in inds(w):
   q,h,j=variables[k0];T[q][h][j]*=-1
  A=[[x[0],x[1],[x[2][6*j+i]for i in range(6)for j in range(6)]]for x in T]
  assert verify(A,(6,6,6))==0
  p=Path(f'FMM-A1996-KW-sign-gauge-153-{k}.txt')
  with p.open('x')as file:
   file.write('6 6 6 153\n')
   for h in range(3):
    for x0 in T:file.write(' '.join(map(str,x0[h]))+'\n')
  saved.append([str(p),contacts,total,list(L),t])
 R=dict(seed=P,variables=len(variables),affine_dimension=len(free),physical_sign_gauge_rank=g0,quotient_dimension=len(Q),distinct_sign_classes=len(S),
   shared_binary_pair_count=len(tests),base=S[0],best=score[0],saved=saved,all_scores=S)
 print({k:v for k,v in R.items()if k not in ('saved','all_scores')},flush=True)
 with open('FMM-A1996-KW-strict153-sign-gauge-quotient-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
