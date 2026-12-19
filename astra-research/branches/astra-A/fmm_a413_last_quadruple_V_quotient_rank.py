"""Project away BOTH helper V directions, then certify rank≥17 of the retained packet if tractable."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span
from fmm_a396_coset_packet_koszul import compact

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=53);p.add_argument('--transpose',action='store_true');a=p.parse_args();Z=json.loads(a.source.read_bytes());T=next(iter(read(Path(Z['source']))));S=[T[i]for i in Z['packet']];L=[297,300,302,310];B={}
 for j in L:add(B,T[j][1],0)
 assert len(B)==2
 def red(x):
  for j in sorted(B):
   if x>>j&1:x^=B[j][0]
  return x
 U,x=compact([q[0]for q in S]);V,y=compact([red(q[1])for q in S]);W,z=compact([q[2]for q in S]);assert (U,V,W)==(7,12,8)
 if a.transpose:U,W=W,U;x,z=z,x
 K=[0]*V
 for x0,y0,z0 in zip(x,y,z):
  q=sum(z0<<(j*W)for j in pos(x0));
  for i in pos(y0):K[i]^=q
 B0={};
 for b in K:add(B0,b,0)
 V=len(B0);rows=[p for p,q in B0.values()];B1={};rk1=0
 for u,w in product(range(1,1<<U),range(1,1<<W)):
  x=sum(w<<(i*W)for i in pos(u));
  if in_span(B0,x):add(B1,x,0);rk1+=1
 t=V+4-len(B1)
 print(dict(quotient_dim=(U,V,W),rank1_inside=rk1,zero_span=len(B1),four_flag_threshold=t),flush=True)
 f=a.out.with_suffix('.txt');
 with f.open('x')as fp:print(U,W,V,0,file=fp);print(*rows,file=fp)
 status='incomplete';L0=[];exe='tmp/fmm_a375_packet19_repeated_point_forces_rank8_flags' if not a.transpose else 'tmp/fmm_a365_packet19_low_rank_triple_factorization_flags';
 if V==12 and t>=13:
  with f.open()as fp:r=subprocess.run([exe,str(a.seconds)],stdin=fp,capture_output=True,text=True,timeout=a.seconds+7,check=True)
  a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L0=r.stdout.strip().splitlines();
  if L0 and L0[-1].startswith('DONE 1 1 1 ') and all(not x.startswith('WIN ')for x in L0):status='no-rank16'
  if any(x.startswith('WIN ')for x in L0):status='quotient-rank16-possible'
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),input=str(f),transpose=a.transpose,reduced_dims=[U,V,W],rank_one_inside=rk1,zero_span_rank=len(B1),required_lift_without_zero=t,status=status,summary=L0[-6:],scope='All four helper V factors land zero. If quotient has rank≥17, any putative 18-term first-projected tensor has its outside-W flattening rank at most one (kernel among U×projected-V dyads). No proof is claimed when the rank threshold specific to the checker is not met or search times out.'),fp,indent=2);fp.write('\n')
 print(dict(status=status,last=L0[-4:]),flush=True)
if __name__=='__main__':main()
