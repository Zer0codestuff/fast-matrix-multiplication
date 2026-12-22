"""A2028: exact optimizing all opposite weights in a fixed projected dyad bank."""
from pathlib import Path
from itertools import combinations,product
from collections import Counter,defaultdict
import math,json
from fmm_a2027_KW_nonuniform_sections import restr,dyad,nullspace,components,runs,tensor
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def infer(R,w,z):
 for j in sorted(R,reverse=True):
  if w>>j&1:a,b=R[j];w^=a;z^=b
 return w,z

def solve(block,K,T,g,limit=250000):
 d=len(K);D={i:sum((k>>i&1)<<j for j,k in enumerate(K))for i in block}
 H=Counter((D[i],T[i][g])for i in block);H=sorted(H.items(),key=lambda z:-z[1]);M=len(H)
 if math.comb(M,d)>limit:return None
 best=-1;V=None;cases=0
 for B in combinations(H,d):
  R={}
  for (x,y),_ in B:
   u,v=infer(R,x,y)
   if not u:break
   R[u.bit_length()-1]=u,v
  if len(R)!=d:continue
  y0={x:infer(R,x,0)[1]for x in D.values()}
  z=sum(w for (x,y),w in H if y==y0[x]);cases+=1
  if z>best:V=y0;best=z
 assert V is not None
 for i in block:T[i][g]^=V[D[i]]
 return dict(slots=len(block),nullity=d,count=cases,removed=best,extra=best-d)

def main():
 P=Path('FMM-A2027-KW-free-coefficient-bank-census-result.json');A=json.loads(P.read_text())
 order=sorted(A,key=lambda z:(z['rank'],z['n']))
 bysrc=defaultdict(list)
 for row in order[:50]:bysrc[row['p']].append(row)
 J=[];best=999
 for p,F in runs():
  for row in bysrc[p]:
   u,h=row['u'],row['h'];g=3-h
   T=list(restr(F,u,h));N=len(T);D=[dyad(t[0],t[h])for t in T];L=nullspace(D)
   C=components(L,T);P=[solve(x,y,T,g)for x,y in C]
   if any(x is None for x in P):continue
   Y=[x for x in T if all(x)]
   assert tensor(Y,6,6,6)=={(6*i+j,6*j+k):1<<(6*i+k)for i,j,k in product(range(6),repeat=3)}
   rec=dict(p=p,h=h,u=u,n=N,rank=N-len(L),optimal=len(Y),certificate=P)
   J.append(rec);print(rec,flush=True)
   if len(Y)<best:
    best=len(Y)
    with Path(f'FMM-A2028-KW-optimal-free-bank-F2-r{best}.txt').open('x')as file:
     file.write('6 6 6 '+str(best)+'\n')
     for z in Y:
      file.write(' '.join(map(str,(z[0],z[1],sum((z[2]>>(6*i+j)&1)<<(6*j+i)for i in range(6)for j in range(6)))))+'\n')
 with Path('FMM-A2028-KW-optimal-free-bank-result.json').open('x')as file:json.dump(dict(best=best,analysed=J),file,indent=2)
if __name__=='__main__':main()
