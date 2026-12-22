"""Prescreen projections of C with a whole free L⊗L shift killed at Koszul map level."""
from pathlib import Path
import itertools as it,json,random,math,collections as co
import sympy as sp
from flint import nmod_mat,fmpz_mat
from fmm_a1527_exact_completion_coordinates import exact
def kp(H,h,M,d,cut=''):
 n=len(M);a,b=(h+1)%3,(h+2)%3
 P=list(it.combinations(range(n),d));Q=list(it.combinations(range(n),d+1))
 I={(u,j):i for i,(u,j)in enumerate(it.product(Q,range(9))) if cut!='image' or not (j==8 and n-1 in u)}
 J={(u,k):i for i,(u,k)in enumerate(it.product(P,range(9))) if cut!='domain' or not (k==8 and n-1 not in u)}
 i2={t:i for i,t in enumerate(I)};j2={t:i for i,t in enumerate(J)}
 W=[[(u,q,(-1)**sum(x<q for x in u),tuple(sorted((*u,q))))for q in range(n)if q not in u]for u in P]
 R=[[0]*len(J)for _ in I]
 for k,v in H.items():
    i,j,l=k[h],k[a],k[b]
    for w in W:
        for u,q,s,out in w:
            if M[q][i] and (out,l)in i2 and (u,j)in j2:R[i2[out,l]][j2[u,j]]+=s*v*M[q][i]
 return R
def main():
 H={t:int(v)for t,v in exact().items()if 9 not in t};rr=random.Random(741978)
 data=[];p=1009
 for h in range(3):
    R=[]
    for n in (3,5,7,9):
      for d in ((n-1)//2,):
       hist=co.Counter();best={}
       for j in range(25 if n<9 else 1):
          M=[[rr.randint(-2,2)for _ in range(9)]for _ in range(n)]if n<9 else [[int(i==j)for i in range(9)]for j in range(9)]
          for i in range(n):M[i][-1]=(i==n-1)
          if nmod_mat([[x%p for x in r]for r in M],p).rank()<n:continue
          for cut in ('','image','domain'):
            Z=kp(H,h,M,d,cut);r=nmod_mat([[x%p for x in row]for row in Z],p).rank()
            hist[cut,r]+=1
            if cut not in best or r>best[cut]['modrank']:
                best[cut]=dict(projection=M,modrank=r,exact=fmpz_mat(Z).rank())
       R.append(dict(n=n,d=d,threshold=13*math.comb(n-1,d),best=best,hist=[[c,r,v]for (c,r),v in hist.items()]))
       print(h,n,13*math.comb(n-1,d),[(c,x['modrank'],x['exact'])for c,x in best.items()],flush=True)
    data.append(R)
 with Path('FMM-A1576-free-shift-protected-Koszul-result.json').open('x')as file:json.dump(data,file,indent=2)
if __name__=='__main__':main()
