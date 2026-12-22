"""Exact 6×6 rank-one to rank-three slice census via packed evaluation."""
from pathlib import Path
import math,json,subprocess
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def main():
 p,F=next(load());F=list(map(enc,F))
 u=Path('FMM-A2077-KW-fixed-slice-F2-seed.txt')
 with u.open('x')as file:
  file.write('6 6 6 '+str(len(F))+'\n')
  for t in F:file.write(' '.join(map(str,t))+'\n')
 R=[]
 for d in (1,2,3):
  for h in range(3):
   P=subprocess.run(['./fmm_a2077_KW_fixed_slice_tight_contractions',str(u),str(d),str(h)],input='',text=True,capture_output=True,check=True)
   H={};S=[];C=[];n=None
   for l in P.stdout.splitlines():
    a,*v=l.split()
    if a=='bases':C=[int(v[0]),int(v[2])]
    elif a=='end':n,m=int(v[0]),int(v[2])
    elif a=='near':
     k,v,a0,b,c=map(int,v);x=a0+(b<<64)+(c<<128)
     assert rank([(v>>(6*j))&63 for j in range(6)])==d
     assert x==sum(((v&t[h]).bit_count()%2)<<j for j,t in enumerate(F))and x.bit_count()==k
     S.append([v,x,k])
    else:H[int(a)]=int(v[0])
   n0=math.prod(64-2**j for j in range(d));n1=math.prod(2**d-2**j for j in range(d))
   assert n==n0*n0//n1==sum(H.values())
   print(d,h,n,m,len(S),flush=True)
   R.append(dict(axis=h,rank=d,count=n,min=m,near=S,hist=H))
 with Path('FMM-A2077-KW-fixed-slice-tight-contraction-result.json').open('x')as file:json.dump(dict(source=p,rows=R),file,indent=2)
if __name__=='__main__':main()
