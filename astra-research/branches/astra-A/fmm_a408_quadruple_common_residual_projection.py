"""A342 first two quadruples: quotient away the shared residual W direction."""
from pathlib import Path
import argparse,json,subprocess
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a396_coset_packet_koszul import compact

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=45);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=next(iter(read(Path(Z['source']))));S=[T[i]for i in Z['packet']];I=[];directions=set()
 for C in Z['cases']:
  for Q in C['proof_options']:
   B=Q['best']['surviving_modified_helpers']
   if Q['first_removed']==3 and Q['then_forced'] and Q['last_projection']=='w' and len(B)==1:
    directions.add(int(B[0][1],16));I.append(dict(helpers=C['helpers'],reduction=Q));break
 assert len(I)==2 and len(directions)==1;d=directions.pop();U,x=compact([q[0]for q in S]);V,y=compact([q[1]for q in S]);W,z=compact([q[2]for q in S]+[d]);assert (U,V,W)==(7,14,8)
 v=z.pop();p=v&-v
 H=[(x^(v if x&p else 0))for x in z];
 W,how=compact(H);assert W==7
 K=[0]*V
 for x0,y0,z0 in zip(x,y,how):
  q=sum(z0<<(j*W)for j in pos(x0));
  for i in pos(y0):K[i]^=q
 B={};
 for b in K:add(B,b,0)
 V=len(B);rows=[p for p,q in B.values()];f=a.out.with_suffix('.txt');
 with f.open('x')as fp:print(U,W,V,0,file=fp);print(*rows,file=fp)
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a375_packet19_repeated_point_forces_rank8_flags',str(a.seconds)],stdin=fp,capture_output=True,text=True,timeout=a.seconds+7,check=True)
 a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L=r.stdout.strip().splitlines();status='incomplete'
 if V==14 and L and L[-1].startswith('DONE 1 1 1 ') and all(not x.startswith('WIN ')for x in L):status='no-rank18'
 if any(x.startswith('WIN ')for x in L):status='quotient-rank18-possible'
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),projection_direction=hex(d),input=str(f),reduced_dims=[U,V,W],quadruples=I,status=status,summary=L[-5:],scope='Applying the W projection along the known common residual direction to the rank≤18 consequence removes the surviving helper entirely. Only a certified lower bound 19 for the quotient can conclude both quadruples. A lower quotient is an obstruction to this approach, not a local replacement.'),fp,indent=2);fp.write('\n')
 print(dict(status=status,dim=(U,V,W),last=L[-4:]),flush=True)
if __name__=='__main__':main()
