"""Re-expand all successful heterogeneous projected flags directly as raw exterior matrices."""
from pathlib import Path
from math import comb
import argparse,json
from fmm_a599_six_flag_orbit_proofs_raw_global_replay import wc
def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('log',type=Path);P.add_argument('out',type=Path);a=P.parse_args();L=a.source.read_text().splitlines();i=1;D={}
 while i<len(L):
  f,z,g,r,k,c,p,d0,d1,d2,n=map(int,L[i].split());D[f]=([d0,d1,d2],[tuple(map(int,t.split()))for t in L[i+2:i+2+n]]);i+=n+2
 Q=[]
 for l in a.log.read_text().splitlines():
  if not l.startswith('BEST '):continue
  i,z,g,k,c,p,r,slack,*H=map(int,l.split()[1:]);
  if slack>=0:continue
  F,T=D[i];F=F.copy();F[k]=c
  Z=[tuple(sum(((x&t).bit_count()%2)<<j for j,t in enumerate(H))if s==k else x for s,x in enumerate(z))for z in T]
  v=wc(Z,F,k,p);assert v==r and v>23*comb(c-1,p)
  Q.append([i,k,c,p,r,23*comb(c-1,p)])
 assert len(Q)==len(set(z[0]for z in Q))==98
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),independently_certified=Q,unclosed=sorted(set(D)-{z[0]for z in Q})),fp,indent=2);fp.write('\n')
 print('independently matched',len(Q),'unclosed',sorted(set(D)-{z[0]for z in Q}),flush=True)
if __name__=='__main__':main()
