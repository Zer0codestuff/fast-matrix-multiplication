"""A2081: exact high-rank sparse-slice basin checks and fixed-channels
omission obstructions for the new strict153 chart."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,time
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def main():
 P='FMM-A2077-KW-fixed-slice-F2-seed.txt';X=list(map(int,Path(P).read_text().split()));F=[X[i:i+3]for i in range(4,len(X),3)]
 M=json.load(open('FMM-A2078-KW-near-slice-bootstrap-result.json'));R=[]
 for h in range(3):
  B=[]
  for a,b in product(range(1,64),repeat=2):
   z=sum(b<<(6*i)for i in range(6)if a>>i&1)
   w=sum(((z&t[h]).bit_count()%2)<<j for j,t in enumerate(F))
   B.append((z,w))
  H={k:dict(V['frontier'])for V in M[h]['higher']for k in [V['rank']]if k>=4}
  # Include 4, 5 and 6 channels at once, but only keep structurally
  # extreme slices (gap <=2). The explicit basin may be incomplete
  # outside these neighborhood generators, not inside it.
  P0={x:(w,k)for k,B0 in H.items()for x,w in B0.items()if w.bit_count()<=6*k+2}
  J=list(sorted(P0));t0=time.monotonic();at=0
  while at<len(J) and at<4000 and time.monotonic()-t0<35:
   x=J[at];a,k=P0[x];at+=1
   for y,b in B:
    z=x^y
    if z in P0:continue
    q=a^b;n=q.bit_count()
    if n<24 or n>38:continue
    r=rank([(z>>(6*i))&63 for i in range(6)])
    if r<4 or n>6*r+2:continue
    assert n>=6*r
    P0[z]=q,r;J.append(z)
  strict={x:(w,k)for x,(w,k)in P0.items()if w.bit_count()==6*k}
  near={x:(w,k)for x,(w,k)in P0.items()if w.bit_count()==6*k+1}
  forced=0
  for x,(a,k)in strict.items():forced|=a
  # For a deletion outside the strict support union, any near-tight
  # slice using it becomes tight. Check the intersection of intrinsic
  # opposite index marginals on every remaining used coefficient row.
  bad={}
  for omitted in range(len(F)):
   if (forced>>omitted)&1:continue
   V=[(x,w,k)for x,(w,k)in strict.items()]
   V.extend((x,w,k)for x,(w,k)in near.items()if w>>omitted&1)
   if not V:continue
   def spans(x):
    W=[(x>>(6*i))&63 for i in range(6)]
    C=[sum((W[i]>>j&1)<<i for i in range(6))for j in range(6)]
    def f(U):
     A={0}
     for t in U:A|={t^s for s in A}
     return A
    return f(W),f(C)
   H0=[]
   for i in range(len(F)):
    if i==omitted:continue
    A=set(range(64));B0=set(range(64));P=[]
    for x,w,k in V:
     if w>>i&1:
      U,T=spans(x);A&=U;B0&=T
      P.append(x)
    if len(A)==1 or len(B0)==1:
     bad[omitted]=(i,P)
     break
  rec=dict(axis=h,explored=at,count=len(P0),closed_basin=at==len(J),tight={str(x):[w,k]for x,(w,k)in strict.items()},
           near={str(x):[w,k]for x,(w,k)in near.items()},forced=[i for i in range(len(F))if forced>>i&1],
           impossible_after_omission=bad,remain=[i for i in range(len(F))if not forced>>i&1 and i not in bad])
  print(h,at,len(J),Counter((k,w.bit_count()-6*k)for w,k in P0.values()),'forced',len(rec['forced']),'near contradictions',len(bad),'remain',len(rec['remain']),flush=True)
  R.append(rec)
 with Path('FMM-A2081-KW-tight-slice-omission-frontier-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
