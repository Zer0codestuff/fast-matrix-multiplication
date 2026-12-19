"""Run exact-verified compact mixed seeds, lift any rank<=60 mixed witness to the original 7×7×9 tensor."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos

def xor(xs):
 r=0
 for x in xs:r^=x
 return r

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('lift',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--seed',type=int,default=493);p.add_argument('--runs',type=int,default=12000);p.add_argument('--max-rank',type=int,default=65);a=p.parse_args();d=json.loads(a.source.read_bytes());b=json.loads(a.lift.read_bytes());M=[x['seed']for x in d['seeds'] if len(x['seed'])<=a.max_rank];assert M;f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(len(M),file=fp)
  for X in M:
   print(len(X),file=fp);[print(*x,file=fp)for x in X]
 exe='tmp/fmm_a493_verified_mixed_bridge_seed_beam';
 with f.open()as fp:r=subprocess.run([exe,str(a.seconds),str(a.seed),str(a.runs),str(a.max_rank)],stdin=fp,capture_output=True,text=True,timeout=a.seconds+10,check=True);
 a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L=r.stdout.splitlines();win=[];best=[];Z=json.loads(Path(b['source']).read_bytes());z=Z
 while 'n' not in z:z=json.loads(Path(z['source']).read_bytes());
 P0=set(b['macro_slots']);Ao=Path('FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json');orig=next(iter(read(Ao)));dims=(49,63,63);assert len(orig)==313;D=b['global_lift'];
 def lift(T):return [(xor(D[2][i]for i in pos(w)),xor(D[1][i]for i in pos(v)),xor(D[0][i]for i in pos(u)))for u,v,w in T]
 for j,l in enumerate(L):
  if not (l.startswith('RANK_MAX_MIXED ')or l.startswith('WIN ')or l.startswith('NEW_MIXED ')):continue
  length=int(l.split()[1]);X=[tuple(map(int,x.split()))for x in L[j+1:j+1+length]];assert coeff(X,24,27,24)==coeff(M[0],24,27,24);best.append(dict(kind=l.split()[0],rank=length))
  if length>60:continue
  Y=lift(X)+[x for i,x in enumerate(orig)if i not in P0];assert coeff(Y,*dims)==coeff(orig,*dims)
  h=a.out.with_name(a.out.stem+f'-BINARY-RANK{len(Y)}-{len(win)}.json');
  with h.open('x')as fp:json.dump(dict(n=z['n'],m=len(Y),**{c:[[zz[i]>>k&1 for k in range(dims[i])]for zz in Y]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
  win.append(dict(path=str(h),total_rank=len(Y),macro_rank=length));
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),base=str(a.lift),count=len(M),outcome=[r for r in L if r.startswith(('DONE ','PROFILE '))],lifted=win,bests=best,scope='Search starts in independently verified mixed macros, not at the pure component. All result states reexpand the full compact tensor; any ≤60 rechecked in actual 7×7×9 ambient coefficients.'),f,separators=(',',':'));f.write('\n')
 print(dict(outcome=[r for r in L if r.startswith(('DONE ','PROFILE '))],lifted=win),flush=True)
if __name__=='__main__':main()
