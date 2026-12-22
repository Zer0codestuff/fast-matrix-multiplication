"""A2056: exact physical lifts of candidate shorter fused-packet walks."""
from pathlib import Path
from itertools import product
import json,argparse,subprocess
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2018_KW25_binary_full_shell import tensor,compact
from fmm_a2024_KW_recursive_productive_quotient import cut_axes,full_lift

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seconds',type=int,default=75);P.add_argument('--extra',type=int,default=2)
 P.add_argument('--seed',type=int,default=2056)
 P.add_argument('--output',default='FMM-A2056-KW-18packet-compiled-walk-result.json')
 Q=P.parse_args()
 p,F=next(load());F=list(map(enc,F))
 A=json.load(open('FMM-A2055-KW-nonuniform-pair-fusion-rank-result.json'))
 J=[r for r in A['results']if not r['proof']]
 P0=Path(f'FMM-A2056-seed{Q.seed}-local-jobs.txt');T=[]
 with P0.open('x')as file:
  file.write(str(len(J))+'\n')
  for o in J:
   I=[o['products'][i]for i in o['rest']];S=[F[i]for i in I];W=tensor(S);E,B=cut_axes(W)
   G=[[sum((v>>j&1)<<i for i,j in enumerate(H))for v,H in zip(t,E)]for t in S]
   U,d=compact(W);assert tensor(G)==U
   file.write(' '.join(map(str,(len(G),*d)))+'\n')
   for t in G:file.write(' '.join(map(str,t))+'\n')
   T.append((I,S,B))
 P=subprocess.run(['./fmm_a2056_KW_18packet_compiled_walk',str(P0),str(Q.seconds),str(Q.extra),str(Q.seed)],capture_output=True,check=True,text=True)
 lines=P.stdout.splitlines();print(P.stdout,flush=True)
 O=dict(source=p,seconds=Q.seconds,extra=Q.extra,seed=Q.seed,logs=lines)
 if lines[0].startswith('CANDIDATE '):
  _,j,r=lines[0].split();j=int(j);r=int(r);I,S,B=T[j]
  Y=[list(map(int,t.split()))for t in lines[1:]]
  Z=[[full_lift(B,h,x)for h,x in enumerate(t)]for t in Y]
  assert tensor(Z)==tensor(S)and len(Z)==r<len(I)
  S=[t for i,t in enumerate(F)if i not in set(I)]+Z
  assert len(S)<=152 and tensor(S)=={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
  p=Path(f'FMM-A2056-KW-18packet-r{len(S)}-verified-F2.txt')
  with p.open('x')as file:
   file.write(f'6 6 6 {len(S)}\n')
   for t in S:file.write(' '.join(map(str,t))+'\n')
  O['verified']=p.name;print('VERIFIED',p,flush=True)
 with Path(Q.output).open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
