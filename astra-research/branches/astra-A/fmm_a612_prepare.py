import json
L=open('FMM-A611-heterogeneous-six-flag-actual-wedge-input.txt').read().splitlines();i=1;D={}
while i<len(L):
 j,m,g,r,k,c,p,*X=map(int,L[i].split());N=X.pop();T=[tuple(map(int,t.split()))for t in L[i+2:i+2+N]];D[j]=(X,T);i+=N+2
A=[]
for s in open('FMM-A611-heterogeneous-six-flag-actual-wedge-filter.log'):
 if not s.startswith('BEST '):continue
 i,var,g,k,c,p,r,slack,*H=map(int,s.split()[1:]);
 if i not in (6,65) or (c,r)!=(4,69):continue
 F,T=D[i];a,b=[y for y in range(3)if y!=k];Q=[(t[a],sum(((t[k]&z).bit_count()%2)<<j for j,z in enumerate(H)),t[b])for t in T]
 A.append((10*i+k,F[a],F[b],p,r,Q))
with open('FMM-A612-tight-heterogeneous-six-flag-input.txt','x')as fp:
 print(len(A),file=fp)
 for i,a,b,p,r,T in A:
  print(i,a,b,p,r,len(T),file=fp)
  for t in T:print(*t,file=fp)
