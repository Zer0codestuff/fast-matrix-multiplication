"""Target the smallest open 18-packet fusion, retaining real physical lifts."""
from pathlib import Path
from itertools import product
import argparse,subprocess,json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2018_KW25_binary_full_shell import tensor,compact,slices
from fmm_a2024_KW_recursive_productive_quotient import make_coeff

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--index',type=int,default=0);P.add_argument('--budget',type=int,default=420000000)
 P.add_argument('--output',default='FMM-A2058-KW-excess-four-smallest-fusion-result.json')
 Q=P.parse_args()
 p,F=next(load());F=list(map(enc,F))
 A=json.load(open('FMM-A2055-KW-nonuniform-pair-fusion-rank-result.json'))
 o=[x for x in A['results']if not x['proof']][Q.index]
 I=[o['products'][i]for i in o['rest']];S=[F[i]for i in I];W,d=compact(tensor(S));h=max(range(3),key=lambda j:d[j])
 V,m,k=slices(W,d,h);s=len(S)-1-d[h]
 raw=(d[h],m,k,s,Q.budget,*(t for x in V for t in ((x>>(64*i))&((1<<64)-1)for i in range(4))))
 p0=subprocess.run(['./fmm_a2058_KW_projective_excess_four'],input=' '.join(map(str,raw))+'\n',text=True,capture_output=True,check=True)
 head,*ans=p0.stdout.splitlines();info=list(map(int,head.split()))
 print(head,p0.stderr[-2500:],flush=True)
 O=dict(source=p,products=I,shape=d,mode=h,profile=info,triangle_counts=p0.stderr.splitlines())
 if ans:
  G=make_coeff(S,d,h,ans,V);T=[t for i,t in enumerate(F)if i not in set(I)]+G
  assert len(T)<=152 and tensor(T)=={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
  p1=Path(f'FMM-A2058-KW-residual-{Q.index}-rank{len(T)}-verified-F2.txt')
  with p1.open('x')as file:
   file.write(f'6 6 6 {len(T)}\n')
   for t in T:file.write(' '.join(map(str,t))+'\n')
  O['verified']=p1.name;print('VERIFIED',p1,flush=True)
 with Path(Q.output).open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
