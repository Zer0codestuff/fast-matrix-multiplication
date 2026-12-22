"""A2078: bootstrap exactly enumerated near-tight small rank contractions
to high-rank sparse input slices of the fixed 6³/153 tape."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,subprocess,heapq
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def main():
 P='FMM-A2077-KW-fixed-slice-F2-seed.txt';X=list(map(int,Path(P).read_text().split()));F=[X[i:i+3]for i in range(4,len(X),3)]
 M=[]
 for h in range(3):
  B=[]
  for a,b in product(range(1,64),repeat=2):
   z=sum(b<<(6*i)for i in range(6)if a>>i&1)
   w=sum(((z&t[h]).bit_count()%2)<<j for j,t in enumerate(F))
   B.append((z,w))
  R=subprocess.run(['./fmm_a2078_KW_near_slice_bootstrap',P,'3',str(h)],capture_output=True,check=True,text=True)
  C=[]
  for s in R.stdout.splitlines():
   if s.startswith('near'):
    _,r,x,w,a,b=s.split();x=int(x);q=int(w)+(int(a)<<64)+(int(b)<<128);C.append((x,q))
  print(h,'rank3 start',len(C),Counter(w.bit_count()for x,w in C),flush=True)
  rows=[];A=C
  for k in (4,5,6):
   K={}
   for a,b in A:
    for c,d in B:
     x=a^c;w=b^d;n=w.bit_count()
     if n>6*k+6 or x in K:continue
     if rank([(x>>(6*i))&63 for i in range(6)])!=k:continue
     K[x]=w
   R0=sorted(K.items(),key=lambda z:(z[1].bit_count(),z[0]));A=R0[:600]
   best=A[0][1].bit_count()if A else None
   print(h,k,'new',len(K),'best',best,Counter(w.bit_count()for x,w in A),flush=True)
   rows.append(dict(rank=k,found=len(K),best=best,frontier=A))
   if not A:break
  M.append(dict(axis=h,rank3_near=len(C),higher=rows))
 with Path('FMM-A2078-KW-near-slice-bootstrap-result.json').open('x')as file:json.dump(M,file,indent=2)
if __name__=='__main__':main()
