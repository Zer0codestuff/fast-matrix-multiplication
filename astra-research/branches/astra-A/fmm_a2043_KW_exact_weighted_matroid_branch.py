"""Exact branching for fixed mixed dyad bank support minimization."""
from pathlib import Path
from itertools import product
from collections import Counter
import subprocess,json
from fmm_a2035_KW_mixed_bank_152 import load
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components,tensor
from fmm_a2036_KW_mixed_bank_lazy_circuits import analyze

def main():
 A=load();J=[]
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3;B={}
  for k,(_,F)in enumerate(A):
   for t in F:
    x,y=t[a],t[b];f,w=B.setdefault((x,y),(t.copy(),[0]*len(A)))
    w[k]^=t[h]
  T=[[t[j]if j!=h else w[0]for j in range(3)]for t,w in B.values()]
  V=[dyad(t[a],t[b])for t in T];L=nullspace(V);C=components(L,T)
  I,K=max(C,key=lambda p:len(p[1]))
  row={i:sum((k>>i&1)<<j for j,k in enumerate(K))for i in I}
  Hc=Counter((row[i],T[i][h])for i in I);H=list(Hc);weights=[Hc[k]for k in H]
  base=sum(not T[i][h]for i in I)
  raw=(len(H),base+1,1500000,45000,*(v for (k,y),w in Hc.items()for v in (k,y,w)))
  p=subprocess.run(['./fmm_a2043_KW_exact_weighted_matroid_branch'],input=' '.join(map(str,raw))+'\n',text=True,capture_output=True,check=True)
  head,*ans=p.stdout.splitlines();info=list(map(int,head.split()))
  R=dict(axis=h,n=len(I),groups=len(H),nullity=len(K),target=base+1,profile=info);J.append(R);print(R,flush=True)
  if info[0]!=2:continue
  U=[tuple(map(int,x.split()))for x in ans];P,fail=analyze(U,list(range(len(U))));assert not fail
  for i in I:
   x=row[i];y=T[i][h]
   for j in sorted(P,reverse=True):
    if x>>j&1:a0,b0,_=P[j];x^=a0;y^=b0
   T[i][h]=y
  F=[t for t in T if all(t)];r=len(F)
  assert tensor(F,6,6,6)=={(6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}and r<=152
  with Path(f'FMM-A2043-KW-mixed-bank-axis{h}-r{r}-verified-F2.txt').open('x')as file:
   file.write(f'6 6 6 {r}\n')
   for t in F:file.write(' '.join(map(str,t))+'\n')
  print('VERIFIED',r,flush=True)
 with Path('FMM-A2043-KW-exact-weighted-matroid-branch-result.json').open('x')as file:json.dump(J,file,indent=2)
if __name__=='__main__':main()
