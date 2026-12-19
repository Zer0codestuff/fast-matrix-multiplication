"""Export bit-compact quotient flags and validate C++ search outcomes."""
from pathlib import Path
import argparse,json,subprocess,re
from fmm_a396_coset_packet_koszul import compact
from fmm_a384_dyad_dictionary_bruteforce_audit import add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=32);p.add_argument('--nodes',type=int,default=1800000);p.add_argument('--start',type=int,default=0);p.add_argument('--take',type=int,default=2000);a=p.parse_args();Z=json.loads(a.source.read_bytes());Y=[int(x,16)for x in Z['dyads']];Q=[int(x,16)for x in Z['labels']];r=Z['target_rank'];q=Z['quotient_dim'];C=[tuple(int(x,16)for x in c)for c in Z['core_flags']];
 Yd,y=compact(Y);Qd,xall=compact(Q+[h for C0 in C for h in C0]);assert Yd==r+Qd and Yd<=63;x=xall[:len(Q)];i=len(Q);CC=[]
 for c in C:CC.append(xall[i:i+len(c)]);i+=len(c)
 assert len(xall)==i;F=CC[a.start:a.start+a.take];inp=a.out.with_suffix('.txt');
 with inp.open('x')as f:
  print(len(Y),Yd,r,q,a.seconds,a.nodes,len(F),file=f)
  for x0,y0 in zip(x,y):print(x0,y0,file=f)
  for C0 in F:print(len(C0),*C0,file=f)
 with inp.open()as f:res=subprocess.run(['tmp/fmm_a397_compact_quotient_flag_search'],stdin=f,text=True,capture_output=True,timeout=a.seconds+9,check=True)
 L=res.stdout.strip().splitlines();assert L[-1].startswith('DONE ');out=a.out.with_suffix('.log');out.open('x').write(res.stdout+res.stderr);g=L[-1].split();comp,at,num=map(int,g[1:4]);assert num==len(F);witness=None
 if L[0].startswith('WIN '):
  I=list(map(int,L[0].split()[1:]));B={}
  for j in I:add(B,Y[j],0)
  assert all(in_span(B,int(x,16))for x in Z['target_slices'])and len(I)<=Z['slots']-1;witness=I
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),input=str(inp),started=a.start,total_cores=len(CC),test_cores=num,completed=comp,cores_before_last=at,witness=witness,raw=g[4:],scope='For a current quotient flat F, each occupying label outside lies in a coset of F. An extension by d dimensions can use ≤2^d−1 nonzero cosets; sum of their best independent rank gains modulo the inside lift is an upper bound. Exhaust all occupied extensions, exact one- and two-dimensional completions, and deduplicate through canonical flat bases. Any returned witness is independently checked in ambient coordinates.'),fp,indent=2);fp.write('\n')
 print(res.stdout,flush=True)
if __name__=='__main__':main()
